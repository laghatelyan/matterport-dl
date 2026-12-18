#!/usr/bin/env python3
# ruff: noqa: E722

"""
Downloads virtual tours from matterport.
Usage is either running this program with the URL/pageid as an argument or calling the initiateDownload(URL/pageid) method.
"""

from __future__ import annotations

import time
import urllib.parse
from curl_cffi import requests
from enum import Enum
import asyncio
import aiofiles
import json
import threading
import urllib.request
from urllib.parse import urlparse
import pathlib
import re
import os
import random
import shutil
import sys
from contextvars import ContextVar
from typing import Any, Self, TypeVar, ClassVar, cast
from dataclasses import dataclass

import logging
from tqdm import tqdm
from http.server import HTTPServer, SimpleHTTPRequestHandler
import decimal
# from aiolimiter import AsyncLimiter

if sys.platform == "win32":
    asyncio.set_event_loop_policy(asyncio.WindowsSelectorEventLoopPolicy())


BASE_MATTERPORTDL_DIR = pathlib.Path(__file__).resolve().parent
MAX_CONCURRENT_REQUESTS = 16  # cffi will make sure no more than this many curl workers are used at once
MAX_CONCURRENT_TASKS = 32  # while we could theoretically leave this unbound just relying on MAX_CONCURRENT_REQESTS there is little reason to spawn a million tasks at once

# RATE_LIMITER = AsyncLimiter(5, 1)

# Matterport uses various access keys for a page, when the primary key doesnt work we try some other ones,  note a single model can have 1400+ unique access keys not sure which matter vs not
accesskeys = []
last_get_accesskeys_time = 0
ACCESS_KEYS_PROXY = None
ACCESS_URLS_LOCK = asyncio.Lock()
UPDATING_ACCESS_URLS: ContextVar[bool] = ContextVar("UPDATING_ACCESS_URLS", default=False)
RETRYABLE_SERVER_ERRORS = {500, 502, 503, 504}
ACCESS_KEY_REFRESH_INTERVAL_SECONDS = 280
ACCESS_KEY_EXPIRY_REFRESH_MARGIN_SECONDS = 120
MAX_BACKOFF_SECONDS = 60
RATE_LIMIT_RETRIES = 7
RATE_LIMIT_LOCK = asyncio.Lock()
RATE_LIMIT_UNTIL = 0.0
REQUEST_SPACING_SECONDS = 0.1
REQUEST_SPACING_JITTER_SECONDS = 0.05
CURRENT_REQUEST_SPACING_SECONDS = REQUEST_SPACING_SECONDS
MAX_REQUEST_SPACING_SECONDS = 2.0
PROXY_LIST: list[str] = []
PROXY_INDEX = 0
PROXY_LOCK = asyncio.Lock()
PROXY_ROUND_COOLDOWN_SECONDS = 20
PROXY_FAILURE_ROUNDS = 2
SERVER_ERROR_RETRIES = 5
PROXY_VALIDATION_URLS = [
    "https://my.matterport.com/show/?m=PiwF9JXNsrJ",
    "https://my.matterport.com/show/?m=RzqiFTybqAB",
    "https://my.matterport.com/show/?m=P9cgFFtBnqC",
    "https://my.matterport.com/show/?m=eZiZH1WHTj7",
]


dirsMadeCache: dict[str, bool] = {}


def makeDirs(dirname):
    global dirsMadeCache
    if dirname in dirsMadeCache:
        return
    pathlib.Path(dirname).mkdir(parents=True, exist_ok=True)
    dirsMadeCache[dirname] = True


def mainMsgLog(msg: str):
    logging.info(msg)
    if not CLA.getCommandLineArg(CommandLineArg.CONSOLE_LOG):
        print(msg)


def getModifiedName(filename: str):
    filename, _, query = filename.partition("?")
    basename = filename
    ext = ""
    pos = filename.rfind(".")
    if pos != -1:
        ext = basename[pos + 1 :]
        basename = basename[0:pos]
    if query:
        ext += "?" + query
    return f"{basename}.modified.{ext}"


def getVariants():
    variants = []
    depths = ["512", "1k", "2k", "4k"]
    for depth in range(4):
        z = depths[depth]
        for x in range(2**depth):
            for y in range(2**depth):
                for face in range(6):
                    variants.append(f"{z}_face{face}_{x}_{y}.jpg")
    return variants


async def downloadUUID(accessurl, uuid):
    meshes_accessurl = await getNewAccessUrl(pageId, accessurl, "meshes")
    await downloadFile("UUID_DAM50K", True, meshes_accessurl.format(filename=f"{uuid}_50k.dam"), f"{uuid}_50k.dam")
    shutil.copy(f"{uuid}_50k.dam", f"..{os.path.sep}{uuid}_50k.dam")
    cur_file = ""
    tilesets_accessurl = await getNewAccessUrl(pageId, accessurl, "tilesets")
    try:
        for i in range(1000):  # basically download until on first failure and assume that is all of them, maybe we should be going to on first 404 or osmething:)
            cur_file = tilesets_accessurl.format(filename=f"{uuid}_50k_texture_jpg_high/{uuid}_50k_{i:03d}.jpg")
            await downloadFile("UUID_TEXTURE_HIGH", True, cur_file, f"{uuid}_50k_texture_jpg_high/{uuid}_50k_{i:03d}.jpg")
            cur_file = tilesets_accessurl.format(filename=f"{uuid}_50k_texture_jpg_low/{uuid}_50k_{i:03d}.jpg")
            await downloadFile("UUID_TEXTURE_LOW", True, cur_file, f"{uuid}_50k_texture_jpg_low/{uuid}_50k_{i:03d}.jpg")
    except Exception as ex:
        logging.warning(f"Exception downloading file: {cur_file} of: {str(ex)}")
        pass  # very lazy and bad way to only download required files


async def downloadSweeps(accessurl, sweeps):
    textures_accessurl = await getNewAccessUrl(pageId, accessurl, "textures")
    toDownload: list[AsyncDownloadItem] = []
    for sweep in sweeps:
        sweep = sweep.replace("-", "")
        for variant in getVariants():
            toDownload.append(AsyncDownloadItem("MODEL_SWEEPS", True, textures_accessurl.format(filename=f"tiles/{sweep}/{variant}") + "&imageopt=1", f"tiles/{sweep}/{variant}"))
    await AsyncArrayDownload(toDownload)


async def downloadFileWithJSONPostAndGetText(type, shouldExist, url, file, post_json_str, descriptor, always_download=False):
    if not CLA.getCommandLineArg(CommandLineArg.TILDE):
        file = file.replace("~", "_")

    await downloadFileWithJSONPost(type, shouldExist, url, file, post_json_str, descriptor, always_download)
    if not os.path.exists(file):
        return ""
    else:
        async with aiofiles.open(file, "r", encoding="UTF-8") as f:
            return await f.read()


async def downloadFileWithJSONPost(type, shouldExist, url, file, post_json_str, descriptor, always_download=False):
    global OUR_SESSION
    if not CLA.getCommandLineArg(CommandLineArg.TILDE):
        file = file.replace("~", "_")
    if "/" in file:
        makeDirs(os.path.dirname(file))

    if not CLA.getCommandLineArg(CommandLineArg.DOWNLOAD) or (os.path.exists(file) and not always_download):  # skip already downloaded files except index.html which is really json possibly wit hnewer access keys?
        logUrlDownloadSkipped(type, file, url, descriptor)
        return

    reqId = logUrlDownloadStart(type, file, url, descriptor, shouldExist)
    try:
        resp: requests.Response = await post_with_retry(url, headers={"Content-Type": "application/json"}, data=bytes(post_json_str, "utf-8"))
        # req.add_header('Content-Length', len(body_bytes))
        async with aiofiles.open(file, "wb") as the_file:
            await the_file.write(resp.content)
        logUrlDownloadFinish(type, file, url, descriptor, shouldExist, reqId)
    except Exception as ex:
        logUrlDownloadFinish(type, file, url, descriptor, shouldExist, reqId, ex)
        raise ex


async def GetTextOnlyRequest(type, shouldExist, url, post_data=None) -> str:
    global PROGRESS
    useTmpFileName = ""
    async with aiofiles.tempfile.NamedTemporaryFile(delete_on_close=False) as tmpFile:  # type: ignore
        useTmpFileName = cast(str, tmpFile.name)

    result = await downloadFileAndGetText(type, shouldExist, url, useTmpFileName, post_data)
    PROGRESS.Increment(ProgressType.Request, -1)
    PROGRESS.Increment(ProgressType.Success, -1)
    try:
        os.remove(useTmpFileName)
    except:
        pass
    return result


async def downloadFileAndGetText(type, shouldExist, url, file, post_data=None, isBinary=False, always_download=False):
    if not CLA.getCommandLineArg(CommandLineArg.TILDE):
        file = file.replace("~", "_")

    await downloadFile(type, shouldExist, url, file, post_data, always_download)
    if not os.path.exists(file):
        return ""
    else:
        readMode = "r"
        encoding = "UTF-8"
        if isBinary:
            readMode = "rb"
            encoding = None
        async with aiofiles.open(file, readMode, encoding=encoding) as f:  # type: ignore - r and rb are handled but by diff overload groups
            return await f.read()


def getStatusCode(error):
    response = getattr(error, "response", None)
    status_code = getattr(response, "status_code", None)
    if status_code is None:
        status_code = getattr(response, "status", None)
    if status_code is None:
        status_code = getattr(error, "status_code", None)
    if status_code is None:
        status_code = getattr(error, "code", None)
    if status_code is None:
        match = re.search(r"\bHTTP\s+Error\s+(\d{3})\b", str(error))
        if match:
            status_code = match.group(1)
    try:
        return int(status_code) if status_code is not None else None
    except (TypeError, ValueError):
        return None


def normalize_access_key(key):
    if not key:
        return ""
    return key.split("?")[-1].lstrip("?")


def unique_access_keys(keys):
    seen = set()
    unique_keys = []
    for key in keys:
        key = normalize_access_key(key)
        if key and key not in seen:
            seen.add(key)
            unique_keys.append(key)
    return unique_keys


def get_query_param(url_or_key, param):
    query = url_or_key.split("?", 1)[-1]
    values = urllib.parse.parse_qs(query).get(param)
    return values[0] if values else None


def replace_url_access_key(url, accesskey):
    accesskey = normalize_access_key(accesskey)
    if not accesskey:
        return url
    if "?" not in url:
        return url
    if "k=" not in accesskey:
        scope = get_query_param(url, "k")
        if scope:
            accesskey = f"{accesskey}&k={urllib.parse.quote(scope, safe='')}"
    return f"{url.split('?')[0]}?{accesskey}"


def access_key_expires_at(url_or_key):
    match = re.search(r"(?:^|[?&])t=[^-&]+-[^-&]+-(\d{10})-", url_or_key)
    if not match:
        return None
    try:
        return int(match.group(1))
    except ValueError:
        return None


def access_key_is_expired(url_or_key):
    expires_at = access_key_expires_at(url_or_key)
    return expires_at is not None and expires_at <= time.time() + ACCESS_KEY_EXPIRY_REFRESH_MARGIN_SECONDS


def get_fresh_accesskeys(url=""):
    fresh_keys = [key for key in accesskeys if not access_key_is_expired(key)]
    usable_keys = fresh_keys or accesskeys
    scope = get_query_param(url, "k") if url else None
    if scope:
        scoped_keys = [key for key in usable_keys if get_query_param(key, "k") == scope]
        if scoped_keys:
            return scoped_keys
    return usable_keys


async def access_keys_need_proxy_refresh():
    if not PROXY_LIST or not accesskeys:
        return False
    return await get_current_proxy() != ACCESS_KEYS_PROXY


def retry_after_seconds(response, attempt):
    retry_after = response.headers.get("Retry-After")
    if retry_after is not None:
        try:
            return min(max(float(retry_after), 0), MAX_BACKOFF_SECONDS)
        except (TypeError, ValueError):
            pass
    return min(2**attempt, MAX_BACKOFF_SECONDS)


def normalize_proxy(proxy):
    proxy = proxy.strip()
    if not proxy:
        return ""
    if "://" not in proxy:
        proxy = f"http://{proxy}"
    return proxy


def parse_proxy_list(proxy_list):
    if not proxy_list:
        return []
    if os.path.exists(proxy_list):
        with open(proxy_list, "r", encoding="UTF-8") as f:
            proxy_list = f.read()
    proxies = re.split(r"[\s,;]+", proxy_list)
    return [proxy for proxy in (normalize_proxy(proxy) for proxy in proxies) if proxy]


def proxy_config(proxy):
    if not proxy:
        return None
    return {"http": proxy, "https": proxy}


async def get_current_proxy():
    if not PROXY_LIST:
        return None
    async with PROXY_LOCK:
        return PROXY_LIST[PROXY_INDEX % len(PROXY_LIST)]


async def rotate_proxy(reason, url, used_proxy=None):
    global PROXY_INDEX
    if len(PROXY_LIST) <= 1:
        return False
    async with PROXY_LOCK:
        old_proxy = PROXY_LIST[PROXY_INDEX % len(PROXY_LIST)]
        if used_proxy is not None and old_proxy != used_proxy:
            logging.info(f"Proxy already rotated after {reason}: {used_proxy} -> {old_proxy} for {url}")
            return True
        PROXY_INDEX = (PROXY_INDEX + 1) % len(PROXY_LIST)
        new_proxy = PROXY_LIST[PROXY_INDEX]
        logging.warning(f"Rotating proxy after {reason}: {old_proxy} -> {new_proxy} for {url}")
        return True


async def wait_for_request_slot():
    global RATE_LIMIT_UNTIL
    while True:
        async with RATE_LIMIT_LOCK:
            now = time.monotonic()
            wait_seconds = RATE_LIMIT_UNTIL - now
            if wait_seconds <= 0:
                RATE_LIMIT_UNTIL = now + CURRENT_REQUEST_SPACING_SECONDS + random.uniform(0, REQUEST_SPACING_JITTER_SECONDS)
                return
        await asyncio.sleep(wait_seconds)


async def slow_down_requests():
    global CURRENT_REQUEST_SPACING_SECONDS
    async with RATE_LIMIT_LOCK:
        CURRENT_REQUEST_SPACING_SECONDS = min(CURRENT_REQUEST_SPACING_SECONDS * 1.35, MAX_REQUEST_SPACING_SECONDS)
        logging.warning(f"Slowing request pace to one request every {CURRENT_REQUEST_SPACING_SECONDS:.2f} seconds")


async def speed_up_requests():
    global CURRENT_REQUEST_SPACING_SECONDS
    async with RATE_LIMIT_LOCK:
        CURRENT_REQUEST_SPACING_SECONDS = max(REQUEST_SPACING_SECONDS, CURRENT_REQUEST_SPACING_SECONDS * 0.995)


async def set_rate_limit_cooldown(wait_seconds, url):
    global RATE_LIMIT_UNTIL
    async with RATE_LIMIT_LOCK:
        next_allowed_time = time.monotonic() + wait_seconds
        if next_allowed_time > RATE_LIMIT_UNTIL:
            RATE_LIMIT_UNTIL = next_allowed_time
            logging.warning(f"Received HTTP 429 for {url}; shared retry cooldown is {wait_seconds:g} seconds")


async def request_once(method, url, **kwargs):
    used_proxy = None
    if "proxies" not in kwargs:
        used_proxy = await get_current_proxy()
        use_proxy_config = proxy_config(used_proxy)
        if use_proxy_config:
            kwargs["proxies"] = use_proxy_config
    logging.info(f"Selected proxy {used_proxy or 'direct connection'} for {method} {url}")
    async with MAX_TASKS_SEMAPHORE:
        try:
            response = await OUR_SESSION.request(url=url, method=method, **kwargs)
        except Exception as err:
            setattr(err, "_mpd_used_proxy", used_proxy)
            raise
    return response, used_proxy


async def proxy_passes_validation(proxy):
    if not proxy:
        return True

    for validation_url in PROXY_VALIDATION_URLS:
        await wait_for_request_slot()
        try:
            response, _ = await request_once("GET", validation_url, proxies=proxy_config(proxy))
        except Exception as err:
            logging.warning(f"Proxy validation failed through {proxy} for {validation_url}: {err}")
            continue
        if response.status_code != 403:
            logging.info(f"Proxy validation passed through {proxy} for {validation_url} with HTTP {response.status_code}")
            return True
        logging.warning(f"Proxy validation received HTTP 403 through {proxy} for {validation_url}")

    logging.warning(f"Proxy validation failed through {proxy}: all validation URLs returned HTTP 403 or failed")
    return False


async def request_with_retry(method, url, **kwargs):
    rate_limit_attempt = 0
    proxy_failure_attempt = 0
    server_error_attempt = 0
    proxy_validation_attempt = 0
    while True:
        await wait_for_request_slot()
        try:
            response, used_proxy = await request_once(method, url, **kwargs)
        except Exception as err:
            used_proxy = getattr(err, "_mpd_used_proxy", None)
            if used_proxy and len(PROXY_LIST) > 1:
                proxy_failure_attempt += 1
                logging.warning(f"Proxy request failed through {used_proxy}: {err}; rotating proxy for {url}")
                await rotate_proxy("proxy failure", url, used_proxy)
                if proxy_failure_attempt % len(PROXY_LIST) == 0:
                    await set_rate_limit_cooldown(PROXY_ROUND_COOLDOWN_SECONDS, url)
                if proxy_failure_attempt < len(PROXY_LIST) * PROXY_FAILURE_ROUNDS:
                    continue
            raise

        if response.status_code == 429:
            if rate_limit_attempt >= RATE_LIMIT_RETRIES:
                logging.error(f"Received HTTP 429 for {url}; retry limit exceeded")
                response.raise_for_status()

            wait_seconds = retry_after_seconds(response, rate_limit_attempt)
            rate_limit_attempt += 1
            rotated = await rotate_proxy("HTTP 429", url, used_proxy)
            if rotated:
                if rate_limit_attempt % len(PROXY_LIST) == 0:
                    await set_rate_limit_cooldown(min(wait_seconds, PROXY_ROUND_COOLDOWN_SECONDS), url)
                continue

            await slow_down_requests()
            await set_rate_limit_cooldown(wait_seconds, url)
            continue

        if response.status_code == 403 and used_proxy and len(PROXY_LIST) > 1:
            proxy_validation_attempt += 1
            if not await proxy_passes_validation(used_proxy):
                await rotate_proxy("HTTP 403 proxy validation", url, used_proxy)
                if proxy_validation_attempt % len(PROXY_LIST) == 0:
                    await set_rate_limit_cooldown(PROXY_ROUND_COOLDOWN_SECONDS, url)
                if proxy_validation_attempt < len(PROXY_LIST) * PROXY_FAILURE_ROUNDS:
                    continue

        if response.status_code in RETRYABLE_SERVER_ERRORS and server_error_attempt < SERVER_ERROR_RETRIES:
            wait_seconds = min(2**server_error_attempt, MAX_BACKOFF_SECONDS)
            server_error_attempt += 1
            logging.warning(f"Received HTTP {response.status_code} for {url}; retrying in {wait_seconds} seconds")
            await asyncio.sleep(wait_seconds)
            continue

        response.raise_for_status()
        await speed_up_requests()
        logging.info(f"Request succeeded through {used_proxy or 'direct connection'} for {method} {url}")
        return response


async def get_with_retry(url):
    return await request_with_retry("GET", url)


async def post_with_retry(url, **kwargs):
    return await request_with_retry("POST", url, **kwargs)


# Add type parameter, shortResourcePath, shouldExist
async def downloadFile(type, shouldExist, url, file, post_data=None, always_download=False, get_or_replace_key=True):
    global accesskeys, MAX_TASKS_SEMAPHORE, OUR_SESSION, pageId
    if get_or_replace_key:
        url = GetOrReplaceKey(url, False)

    if not CLA.getCommandLineArg(CommandLineArg.TILDE):
        file = file.replace("~", "_")

    if "/" in file:
        makeDirs(os.path.dirname(file))
    if "?" in file:
        file = file.split("?")[0]

    if not CLA.getCommandLineArg(CommandLineArg.DOWNLOAD) or (os.path.exists(file) and not always_download):  # skip already downloaded files except idnex.html which is really json possibly wit hnewer access keys?
        logUrlDownloadSkipped(type, file, url, "")
        return

    if "?t=" in url and (access_key_is_expired(url) or await access_keys_need_proxy_refresh()):
        logging.warning(f"Accesskey is expired or belongs to another proxy for {url}; refreshing before request")
        await setAccessURLs(pageId, True)
        fresh_accesskeys = get_fresh_accesskeys(url)
        if fresh_accesskeys:
            url = replace_url_access_key(url, fresh_accesskeys[0])

    reqId = logUrlDownloadStart(type, file, url, "", shouldExist)
    try:
        # async with RATE_LIMITER:
        response = await get_with_retry(url)
        # print(url)
        # print("___---___---___")
        # print(response.headers)
        async with aiofiles.open(file, "wb") as f:
            await f.write(response.content)
        logUrlDownloadFinish(type, file, url, "", shouldExist, reqId)
        return
    except Exception as err:
        status_code = getStatusCode(err)
        if status_code not in {403, 410}:
            logUrlDownloadFinish(type, file, url, "", shouldExist, reqId, err)
            raise err

        logging.warning(f"Received HTTP {status_code} for {url}; refreshing accesskeys")
        await setAccessURLs(pageId, True)
        # Try again but with different accesskeys
        if "?t=" in url:
            for accessurl in get_fresh_accesskeys(url):
                url2 = ""
                try:
                    url2 = replace_url_access_key(url, accessurl)
                    response = await get_with_retry(url2)

                    async with aiofiles.open(file, "wb") as f:
                        await f.write(response.content)
                    logUrlDownloadFinish(type, file, url2, "", shouldExist, reqId)
                    return
                except Exception as err2:
                    status_code2 = getStatusCode(err2)
                    if status_code2 in {403, 410}:
                        logUrlDownloadFinish(type, file, url2, "", shouldExist, reqId, err2, True)
                        continue
                    logUrlDownloadFinish(type, file, url2, "", shouldExist, reqId, err2)
                    raise err2
        logUrlDownloadFinish(type, file, url, "", shouldExist, reqId, err)
        raise err


def validUntilFix(text):
    return re.sub(r"validUntil\"\s*:\s*\"20[\d]{2}-[\d]{2}-[\d]{2}T", 'validUntil":"2099-01-01T', text)

async def downloadGraphModels(pageid):
    global GRAPH_DATA_REQ
    makeDirs("api/mp/models")

    for key in GRAPH_DATA_REQ:
        file_path_base = f"api/mp/models/graph_{key}"
        file_path = f"{file_path_base}.json"
        text = await downloadFileWithJSONPostAndGetText("GRAPH_MODEL", True, "https://my.matterport.com/api/mp/models/graph", file_path, GRAPH_DATA_REQ[key], key, True) # CLA.getCommandLineArg(CommandLineArg.ALWAYS_DOWNLOAD_GRAPH_REQS)

        # Patch (graph_GetModelDetails.json & graph_GetSnapshots.json and such) URLs to Get files form local server instead of https://cdn-2.matterport.com/
        if CLA.getCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT):
            text = text.replace("https://cdn-2.matterport.com", "http://127.0.0.1:8080")  # without the localhost it seems like it may try to do diff
        text = validUntilFix(text)

        async with aiofiles.open(getModifiedName(file_path), "w", encoding="UTF-8") as f:
            await f.write(text)


ProgressType = Enum("ProgressType", ["Request", "Success", "Skipped", "Failed404", "Failed403", "FailedUnknown"])


class ProgressStats:
    def __str__(self):
        return f"Total fetches: {self.TotalPosRequests()} {self.ValStr(ProgressType.Skipped)} actual {self.ValStr(ProgressType.Request)} {self.ValStr(ProgressType.Success)} {self.ValStr(ProgressType.Failed403)} {self.ValStr(ProgressType.Failed404)} {self.ValStr(ProgressType.FailedUnknown)}"

    def __init__(self):
        self.stats: dict[ProgressType, int] = dict()
        # self.locks : dict[ProgressType,asyncio.Semaphore] = dict()
        self.locks: dict[ProgressType, threading.Lock] = dict()
        for typ in ProgressType:
            self.stats[typ] = 0
            self.locks[typ] = threading.Lock()

    def Val(self, typ: ProgressType):
        return self.stats[typ]

    def TotalPosRequests(self):
        return self.Val(ProgressType.Request) + self.Val(ProgressType.Skipped)

    def ValStr(self, typ: ProgressType):
        val = self.Val(typ)
        perc = f" ({val/self.TotalPosRequests():.0%})"
        return f"{typ.name}: {self.Val(typ)}{perc}"

    def Increment(self, typ: ProgressType, amt: int = 1):
        with self.locks[typ]:
            self.stats[typ] += 1
            return self.stats[typ]


PROGRESS = ProgressStats()


def logUrlDownloadFinish(type, localTarget, url, additionalParams, shouldExist, requestID, error=None, altUrlExists=False):
    global PROGRESS
    logLevel = logging.INFO
    prefix = "Finished"
    if error:
        if altUrlExists:
            logLevel = logging.WARNING
            error = f"PartErr of: {error}"
            prefix = "aTryFail"
        else:
            logLevel = logging.ERROR
            error = f"Error of: {error}"
            prefix = "aFailure"
            PROGRESS.Increment(ProgressType.Failed403 if "403" in error else ProgressType.Failed404 if "404" in error else ProgressType.FailedUnknown)
    else:
        PROGRESS.Increment(ProgressType.Success)
        error = ""
    _logUrlDownload(logLevel, prefix, type, localTarget, url, additionalParams, shouldExist, requestID, error)  # not sure if should lower log elve for shouldExist  false


def logUrlDownloadSkipped(type, localTarget, url, additionalParams):
    global PROGRESS
    PROGRESS.Increment(ProgressType.Skipped)
    _logUrlDownload(logging.DEBUG, "Skipped already downloaded", type, localTarget, url, additionalParams, False, "")


def logUrlDownloadStart(type, localTarget, url, additionalParams, shouldExist):
    global PROGRESS
    ourReqId = PROGRESS.Increment(ProgressType.Request)
    _logUrlDownload(logging.DEBUG, "Starting", type, localTarget, url, additionalParams, shouldExist, ourReqId)
    return ourReqId


def _logUrlDownload(logLevel, logPrefix, type, localTarget, url, additionalParams, shouldExist, requestID, optionalResult=None):
    global CLA
    if not CLA.getCommandLineArg(CommandLineArg.DOWNLOAD):
        return
    if optionalResult:
        optionalResult = f"Result: {optionalResult}"
    else:
        optionalResult = ""

    logging.log(logLevel, f"{logPrefix} REQ for {type} {requestID}: should exist: {shouldExist} {optionalResult} File: {localTarget} at url: {url} {additionalParams}")


async def getNewAccessUrl(pageid, accessurl, asset):
    try:
        url = f"https://my.matterport.com/show/?m={pageid}"
        base_page_text = await GetTextOnlyRequest("MAIN", True, url)

        pattern = r'window\.MP_PREFETCHED_MODELDATA\s*=\s*parseJSON\("(.*)"\)'
        match = re.search(pattern, base_page_text.encode("utf-8", errors="ignore").decode("unicode-escape"))
        # print(match.group(1))
        if match:
            data = json.loads(match.group(1))
            if asset == "meshes":
                url_template = data["queries"]["GetModelPrefetch"]["data"]["model"]["assets"][asset][0]["url"]
            else:
                url_template = data["queries"]["GetModelPrefetch"]["data"]["model"]["assets"][asset][0]["urlTemplate"]
            match = re.search(r'\?t=([^&]+)', url_template)
            if match:
                accesskey_asset = match.group(1)
                accessurl_asset = re.sub(r'\?t=[^&]*', f'?t={accesskey_asset}', accessurl)
                return accessurl_asset
            else:
                raise Exception("Failed to find access key")
        else:
            raise Exception("Failed to find model data")
    except Exception as err:
        logging.error(f"LA_LOG: {err}")

async def downloadAssets(base):
    global PROGRESS

    # not really used any more unless we run into bad results
    numeric_js_files = [30, 39, 46, 47, 58, 62, 66, 76, 79, 134, 136, 143, 164, 207, 250, 251, 260, 300, 309, 316, 321, 330, 356, 371, 376, 383, 385, 386, 393, 399, 422, 423, 438, 464, 519, 521, 524, 525, 539, 564, 580, 584, 606, 614, 633, 666, 670, 674, 718, 721, 726, 755, 764, 769, 794, 828, 833, 838, 856, 926, 932, 933, 934, 947, 976, 995]

    language_codes = ["af", "sq", "ar-SA", "ar-IQ", "ar-EG", "ar-LY", "ar-DZ", "ar-MA", "ar-TN", "ar-OM", "ar-YE", "ar-SY", "ar-JO", "ar-LB", "ar-KW", "ar-AE", "ar-BH", "ar-QA", "eu", "bg", "be", "ca", "zh-TW", "zh-CN", "zh-HK", "zh-SG", "hr", "cs", "da", "nl", "nl-BE", "en", "en-US", "en-EG", "en-AU", "en-GB", "en-CA", "en-NZ", "en-IE", "en-ZA", "en-JM", "en-BZ", "en-TT", "et", "fo", "fa", "fi", "fr", "fr-BE", "fr-CA", "fr-CH", "fr-LU", "gd", "gd-IE", "de", "de-CH", "de-AT", "de-LU", "de-LI", "el", "he", "hi", "hu", "is", "id", "it", "it-CH", "ja", "ko", "lv", "lt", "mk", "mt", "no", "pl", "pt-BR", "pt", "rm", "ro", "ro-MO", "ru", "ru-MI", "sz", "sr", "sk", "sl", "sb", "es", "es-AR", "es-GT", "es-CR", "es-PA", "es-DO", "es-MX", "es-VE", "es-CO", "es-PE", "es-EC", "es-CL", "es-UY", "es-PY", "es-BO", "es-SV", "es-HN", "es-NI", "es-PR", "sx", "sv", "sv-FI", "th", "ts", "tn", "tr", "uk", "ur", "ve", "vi", "xh", "ji", "zu"]
    font_files = ["ibm-plex-sans-100", "ibm-plex-sans-100italic", "ibm-plex-sans-200", "ibm-plex-sans-200italic", "ibm-plex-sans-300", "ibm-plex-sans-300italic", "ibm-plex-sans-500", "ibm-plex-sans-500italic", "ibm-plex-sans-600", "ibm-plex-sans-600italic", "ibm-plex-sans-700", "ibm-plex-sans-700italic", "ibm-plex-sans-italic", "ibm-plex-sans-regular", "mp-font", "roboto-100", "roboto-100italic", "roboto-300", "roboto-300italic", "roboto-500", "roboto-500italic", "roboto-700", "roboto-700italic", "roboto-900", "roboto-900italic", "roboto-italic", "roboto-regular"]

    # extension assumed to be .png unless it is .svg or .jpg, for anything else place it in assets
    image_files = ["360_placement_pin_mask", "chrome", "Desktop-help-play-button.svg", "Desktop-help-spacebar", "edge", "escape", "exterior", "exterior_hover", "firefox", "headset-cardboard", "headset-quest", "interior", "interior_hover", "matterport-logo-light.svg", "matterport-logo.svg", "mattertag-disc-128-free.v1", "mobile-help-play-button.svg", "nav_help_360", "nav_help_click_inside", "nav_help_gesture_drag", "nav_help_gesture_drag_two_finger", "nav_help_gesture_pinch", "nav_help_gesture_position", "nav_help_gesture_position_two_finger", "nav_help_gesture_tap", "nav_help_inside_key", "nav_help_keyboard_all", "nav_help_keyboard_left_right", "nav_help_keyboard_up_down", "nav_help_mouse_click", "nav_help_mouse_ctrl_click", "nav_help_mouse_drag_left", "nav_help_mouse_drag_right", "nav_help_mouse_position_left", "nav_help_mouse_position_right", "nav_help_mouse_zoom", "nav_help_tap_inside", "nav_help_zoom_keys", "NoteColor", "NoteIcon", "pinAnchor", "puck_256_red", "roboto-700-42_0", "safari", "scope.svg", "showcase-password-background.jpg", "surface_grid_planar_256", "tagbg", "tagmask", "vert_arrows", "headset-quest-2", "pinIconDefault", "tagColor", "matterport-app-icon.svg"]

    assets = ["js/browser-check.js", "css/showcase.css", "css/unsupported_browser.css", "cursors/grab.png", "cursors/grabbing.png", "cursors/zoom-in.png", "cursors/zoom-out.png", "locale/strings.json", "css/ws-blur.css", "css/core.css", "css/split.css", "css/late.css", "matterport-logo.svg"]

    # downloadFile("my.matterport.com/favicon.ico", "favicon.ico")
    # file = "js/showcase.js"
    typeDict = {}
    # await downloadFile("STATIC_ASSET", True, "https://matterport.com/nextjs-assets/images/favicon.ico", "favicon.ico")  # mainly to avoid the 404
    # showcase_cont = await downloadFileAndGetText(typeDict[file], True, base + file, file, always_download=True)

    # lets try to extract the js files it might be loading and make sure we know them
    # js_extracted = re.findall(r"\.e\(([0-9]{2,3})\)", showcase_cont)
    # js_extracted.sort()
    for asset in assets:
        typeDict[asset] = "STATIC_ASSET"

    for js in numeric_js_files:
        file = f"js/{js}.js"
        typeDict[file] = "STATIC_JS"
        assets.append(file)

    # for js in js_extracted:
    #     file = f"js/{js}.js"
    #     if file not in assets:
    #         typeDict[file] = "DISCOVERED_JS"
    #         assets.append(file)

    for image in image_files:
        if not image.endswith(".jpg") and not image.endswith(".svg"):
            image = image + ".png"
        file = "images/" + image
        typeDict[file] = "STATIC_IMAGE"
        assets.append(file)

    for f in font_files:
        for file in ["fonts/" + f + ".woff", "fonts/" + f + ".woff2"]:
            typeDict[file] = "STATIC_FONT"
            assets.append(file)
    for lc in language_codes:
        file = "locale/messages/strings_" + lc + ".json"
        typeDict[file] = "STATIC_LOCAL_STRINGS"
        assets.append(file)

    toDownload: list[AsyncDownloadItem] = []
    for asset in assets:
        local_file = asset
        type = typeDict[asset]
        if local_file.endswith("/"):
            local_file = local_file + "index.html"
        shouldExist = True
        # if type.startswith("BRUTE"):
        #     shouldExist = False
        toDownload.append(AsyncDownloadItem(type, shouldExist, f"{base}{asset}", local_file))
    await AsyncArrayDownload(toDownload)

    toDownload.clear()
    if CLA.getCommandLineArg(CommandLineArg.BRUTE_JS):
        for x in range(1, 1000):
            file = f"js/{x}.js"
            if file not in assets:
                toDownload.append(AsyncDownloadItem("BRUTE_JS", False, f"{base}{file}", file))
                assets.append(file)
        before = PROGRESS.Val(ProgressType.Success)
        mainMsgLog("Brute force additional JS files...")
        await AsyncArrayDownload(toDownload)
        mainMsgLog(f"Brute forcing found: {PROGRESS.Val(ProgressType.Success)-before} additional JS files")


async def downloadWebglVendors(urls):
    for url in urls:
        await downloadFile("WEBGL_FILE", False, url, urlparse(url).path[1:])


async def setAccessURLs(pageid, force=False):
    global last_get_accesskeys_time, ACCESS_KEYS_PROXY

    if UPDATING_ACCESS_URLS.get():
        logging.info("LA: Already updating accesskeys in this task, skipping nested update")
        return

    if ACCESS_URLS_LOCK.locked():
        logging.info("LA: Waiting for accesskeys update already in progress")

    refresh_started_at = last_get_accesskeys_time
    async with ACCESS_URLS_LOCK:
        current_proxy = await get_current_proxy()
        if force and last_get_accesskeys_time > refresh_started_at and ACCESS_KEYS_PROXY == current_proxy:
            logging.info("LA: Accesskeys were refreshed by another task")
            return

        token = UPDATING_ACCESS_URLS.set(True)
        try:
            await _setAccessURLs(pageid, force)
        finally:
            UPDATING_ACCESS_URLS.reset(token)


async def _setAccessURLs(pageid, force=False):
    global accesskeys, last_get_accesskeys_time, ACCESS_KEYS_PROXY

    elapsed_time = time.time() - last_get_accesskeys_time
    refresh_proxy = await get_current_proxy()
    if not force and elapsed_time <= ACCESS_KEY_REFRESH_INTERVAL_SECONDS and ACCESS_KEYS_PROXY == refresh_proxy:
        logging.info("LA: Less than 280 seconds have passed, skipping getting keys")
        return

    logging.info(f"LA: Starting get new accesskeys")
    logging.info(f"LA: Accesskeys proxy: {ACCESS_KEYS_PROXY}; current proxy: {refresh_proxy}")
    logging.info(f"LA: Previous accesskeys: {accesskeys}")
    new_accesskeys = []

    # Force download graphs for updating keys
    await downloadGraphModels(pageid)

    try:
        with open("api/mp/models/graph_GetModelDetails.json", "r", encoding="UTF-8") as f:
            filejson = json.load(f)
            try:
                new_accesskeys.append(filejson["data"]["model"]["assets"]["meshes"][0]["url"])
                new_accesskeys.append(filejson["data"]["model"]["assets"]["textures"][0]["urlTemplate"])
                new_accesskeys.append(filejson["data"]["model"]["assets"]["tilesets"][0]["urlTemplate"])
            except:
                pass
    
    except Exception as e:
        logging.exception(f"setAccessURLs: Unable to open graph model details output json something probably wrong.....: {e}")

    try:
        url_ga = f"https://my.matterport.com/show/?m={pageid}"
        base_page_text = await downloadFileAndGetText("MAIN", True, url_ga, "index.html", always_download=True)
        match = re.search(r'"(https://cdn-\d*\.matterport\.com/models/[a-z0-9\-_/.]*/)([{}0-9a-z_/<>.]+)([?]t=.*?)"',
                          base_page_text.encode("utf-8", errors="ignore").decode("unicode-escape"))
        if match:
            new_accesskeys.append(match.group(3))
            #accessurl = f"{match.group(1)}~/{{filename}}{match.group(3)}"
        else:
            raise Exception(
                f"Can't find urls, try the main page: {url_ga} in a browser to make sure it loads the model correctly")
    except Exception:
        logging.warning("Can't find urls, try the main page: {url} in a browser to make sure it loads the model correctly")

    for i in range(1, 4):
        url = f"https://my.matterport.com/api/player/models/{pageid}/files?type={i}"
        try:
            response = await get_with_retry(url)
            filejson = response.json()
            if i == 2:
                # Обработка файла типа 2
                new_accesskeys.append(filejson["base.url"])
            elif i == 3:
                # Обработка файла типа 3
                new_accesskeys.append(filejson["templates"][0])
        except Exception:
            logging.info(f"Failed to fetch URL: {url}, status:")
            pass

    # for i in range(1, 4):  # file to url mapping
    #     await downloadFile("FILE_TO_URL_JSON", True, f"https://my.matterport.com/api/player/models/{pageid}/files?type={i}", f"api/player/models/{pageid}/files_type{i}")
    #
    # with open(f"api/player/models/{pageid}/files_type2", "r", encoding="UTF-8") as f:
    #     filejson = json.load(f)
    #     #accesskeys.append(filejson["base.url"].split("?")[-1])
    # with open(f"api/player/models/{pageid}/files_type3", "r", encoding="UTF-8") as f:
    #     filejson = json.load(f)
    #     accesskeys.append(filejson["templates"][0].split("?")[-1])
    try:
        player_api_v2_url = f"https://my.matterport.com/api/v2/player/models/{pageid}"
        player_api_v2 = await get_with_retry(player_api_v2_url)
        player_api_v2 = player_api_v2.json()
        match = re.search(r'(t=[^&]+)', player_api_v2['image'])
        if match:
            t_value = match.group(1)
            new_accesskeys.append(t_value)
            logging.debug(f"New hash: {t_value}")
        else:
            logging.debug("New hash not found")
    except Exception:
        logging.info(f"Failed to fetch URL: {player_api_v2_url}, status:")
        pass

    new_accesskeys = unique_access_keys(new_accesskeys)
    if new_accesskeys:
        accesskeys = new_accesskeys
        last_get_accesskeys_time = time.time()
        ACCESS_KEYS_PROXY = await get_current_proxy()
        logging.info(f"LA: New accesskeys for proxy {ACCESS_KEYS_PROXY}: {accesskeys}")
    else:
        logging.warning("LA: Unable to get new accesskeys; keeping previous accesskeys")


class AsyncDownloadItem:
    def __init__(self, type: str, shouldExist: bool, url: str, file: str):
        self.type = type
        self.shouldExist = shouldExist
        self.url = url
        self.file = file


class ExceptionWhatExceptionTaskGroup(asyncio.TaskGroup):
    def __init__(self):
        super().__init__()
        self._parent_cancel_requested = True  # hacky but required to prevent an aborted task from stopping us from being async

    def _abort(self):  # normally it goes through and cancels all the others now
        return None

    async def __aexit__(self, et, exc, tb):  # at end of block it would throw any exceptions
        try:
            await super().__aexit__(et, exc, tb)
        except:
            pass


async def AsyncArrayDownload(assets: list[AsyncDownloadItem], always_download=False):
    # with tqdm(total=(len(assets))) as pbar:
    async with ExceptionWhatExceptionTaskGroup() as tg:
        for asset in assets:
            # pbar.update(1)
            tg.create_task(downloadFile(asset.type, asset.shouldExist, asset.url, asset.file, always_download=always_download))
            await asyncio.sleep(REQUEST_SPACING_SECONDS / MAX_CONCURRENT_TASKS)  # backpressure for task creation; actual HTTP pacing is in request_with_retry()
            while MAX_TASKS_SEMAPHORE.locked():
                await asyncio.sleep(0.01)


async def downloadInfo(pageid):
    assets = [f"api/v1/jsonstore/model/highlights/{pageid}", f"api/v1/jsonstore/model/Labels/{pageid}", f"api/v1/jsonstore/model/mattertags/{pageid}", f"api/v1/jsonstore/model/measurements/{pageid}", f"api/v1/player/models/{pageid}/thumb?width=1707&dpr=1.5&disable=upscale", f"api/v1/player/models/{pageid}/", f"api/v2/models/{pageid}/sweeps", "api/v2/users/current", f"api/player/models/{pageid}/files", f"api/v1/jsonstore/model/trims/{pageid}", "api/v1/plugins?manifest=true", f"api/v1/jsonstore/model/plugins/{pageid}"]
    toDownload: list[AsyncDownloadItem] = []
    for asset in assets:
        local_file = asset
        if local_file.endswith("/"):
            local_file = local_file + "index.html"
        toDownload.append(AsyncDownloadItem("MODEL_INFO", True, f"https://my.matterport.com/{asset}", local_file))
    await AsyncArrayDownload(toDownload, True)

    makeDirs("api/mp/models")
    with open("api/mp/models/graph", "w", encoding="UTF-8") as f:
        f.write('{"data": "empty"}')
    for i in range(1, 4):  # file to url mapping
        await downloadFile("FILE_TO_URL_JSON", True, f"https://my.matterport.com/api/player/models/{pageid}/files?type={i}", f"api/player/models/{pageid}/files_type{i}")
    await setAccessURLs(pageid)


async def downloadPlugins(pageid):
    pluginJson: Any
    with open("api/v1/plugins", "r", encoding="UTF-8") as f:
        pluginJson = json.loads(f.read())
    for plugin in pluginJson:
        plugPath = f'showcase-sdk/plugins/published/{plugin["name"]}/{plugin["currentVersion"]}/plugin.json'
        await downloadFile("PLUGIN", True, f"https://static.matterport.com/{plugPath}", plugPath)


async def downloadPics(pageid):
    # All these should already be downloaded through AdvancedAssetDownload likely they wont work here without a different access key any more....
    with open(f"api/v1/player/models/{pageid}/index.html", "r", encoding="UTF-8") as f:
        modeldata = json.load(f)
    toDownload: list[AsyncDownloadItem] = []
    for image in modeldata["images"]:
        toDownload.append(AsyncDownloadItem("MODEL_IMAGES", True, image["src"], urlparse(image["src"]).path[1:]))  # want want to use signed_src or download_url?
    await AsyncArrayDownload(toDownload)


async def downloadMainAssets(pageid, accessurl):
    with open(f"api/v1/player/models/{pageid}/index.html", "r", encoding="UTF-8") as f:
        modeldata = json.load(f)
    match = re.search(r"models/([a-z0-9-_./~]*)/\{filename\}", accessurl)
    if match is None:
        raise Exception(f"Unable to extract access model id from url: {accessurl}")
    accessid = match.group(1)
    basePath = f"models/{accessid}"
    if not CLA.getCommandLineArg(CommandLineArg.TILDE):
        basePath = basePath.replace("~", "_")
    makeDirs(basePath)
    os.chdir(basePath)
    await downloadUUID(accessurl, modeldata["job"]["uuid"])
    await downloadSweeps(accessurl, modeldata["sweeps"])

async def downloadAttachments():
    try:
        with open('api/mp/models/graph_GetModelViewPrefetch.json', "r", encoding="UTF-8") as mvp:
            json_data = json.load(mvp)
        for mattertags in json_data['data']['model']['mattertags']:
            try:
                for attachment in mattertags['fileAttachments']:
                    file_path = urllib.parse.urlparse(attachment['url']).path.removeprefix("/")
                    await downloadFile("ATTACHMENTS", True, attachment['url'], file_path)
            except KeyError:
                continue
    except KeyError:
        return False
    except Exception as e:
        logging.error(e)
        mainMsgLog("Failed to download attachments")

async def downloadPluginAttachments():
    try:
        with open('api/mp/models/graph_GetPlugins.json', "r", encoding="UTF-8") as plugins:
            json_data = json.load(plugins)
        for sdk_plugins in json_data['data']['model']['sdkPlugins']:
            try:
                for attachment in sdk_plugins['fileAttachments']:
                    file_path = urllib.parse.urlparse(attachment['url']).path.removeprefix("/")
                    await downloadFile("ATTACHMENTS", True, attachment['url'], file_path)
            except KeyError:
                continue
    except KeyError:
        return False
    except Exception as e:
        logging.error(e)
        mainMsgLog("Failed to download plugins attachments")

async def downloadFloorplansAssets():
    try:
        with open('api/mp/models/graph_GetFloorplans.json', "r", encoding="UTF-8") as file_data:
            json_data = json.load(file_data)
        for floor_plan in json_data['data']['model']['assets']['floorplans']:
            try:
                file_path = urllib.parse.urlparse(floor_plan['url']).path.removeprefix("/")
                await downloadFile("FLOOR_PLAN", True, floor_plan['url'], file_path, get_or_replace_key=False)
            except KeyError:
                continue
    except KeyError:
        return False
    except Exception as e:
        logging.error(e)
        mainMsgLog(f"Failed to download Floor plans assets: {e}")

async def patchGraphs(directory: str, pageID: str):
    async def process_file(file_path: str):
        async with aiofiles.open(file_path, mode='r', encoding='utf-8') as file:
            content = await file.read()

        modified_content = content.replace('~', '_')
        modified_content = modified_content.replace('cdn-2.matterport.com', f'ep.matterport.host/{pageID}')

        async with aiofiles.open(file_path, mode='w', encoding='utf-8') as file:
            await file.write(modified_content)

    tasks = []
    for root, dirs, files in os.walk(directory):
        for file_name in files:
            if file_name.endswith('.modified.json'):
                file_path = os.path.join(root, file_name)
                tasks.append(process_file(file_path))

    await asyncio.gather(*tasks)

# Patch showcase.js to fix expiration issue
def patchShowcase():
    showcaseJs = "js/showcase.js"
    with open(showcaseJs, "r", encoding="UTF-8") as f:
        j = f.read()
    j = re.sub(r"\&\&\(!e.expires\|\|.{1,10}\*e.expires>Date.now\(\)\)", "", j)  # old
    j = j.replace("this.urlContainer.expires", "Date.now()")  # newer
    j = j.replace("this.onStale", "this.onStal")  # even newer
    if CLA.getCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT):
        j = j.replace('"/api/mp/', '`${window.location.pathname}`+"api/mp/')
        j = j.replace("${this.baseUrl}", "${window.location.origin}${window.location.pathname}")

    j = j.replace('e.get("https://static.matterport.com/geoip/",{responseType:"json",priority:n.ru.LOW})', '{"country_code":"US","country_name":"united states","region":"CA","city":"los angeles"}')
    if CLA.getCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT):
        j = j.replace("https://static.matterport.com", "")
    with open(getModifiedName(showcaseJs), "w", encoding="UTF-8") as f:
        f.write(j)


#    j = j.replace('"POST"','"GET"') #no post requests for external hosted
#    with open("js/showcase.js","w",encoding="UTF-8") as f:
#        f.write(j)


def drange(x, y, jump):
    while x < y:
        yield float(x)
        x += decimal.Decimal(jump)


KNOWN_ACCESS_KEY = None
KEY_REPLACE_ACTIVE = True


def EnableDisableKeyReplacement(enabled):
    global KEY_REPLACE_ACTIVE
    KEY_REPLACE_ACTIVE = enabled


def GetOrReplaceKey(url, is_read_key):
    global KNOWN_ACCESS_KEY, KEY_REPLACE_ACTIVE
    if not KEY_REPLACE_ACTIVE:
        return url
    # key_regex = r'(t=2\-.+?\-[0-9])(&|$|")'
    key_regex = r"(t=(.+?)&k)"
    match = re.search(key_regex, url)
    if match is None:
        return url
    url_key = match.group(1)
    if KNOWN_ACCESS_KEY is None and is_read_key:
        KNOWN_ACCESS_KEY = url_key
    elif not is_read_key and KNOWN_ACCESS_KEY:
        url = url.replace(url_key, KNOWN_ACCESS_KEY)
    return url


def DebugSaveFile(fileName, fileContent):
    mainMsgLog(f"Saved debug file: {fileName}")
    with open(f"debug/{fileName}", "w") as the_file:
        the_file.write(fileContent)


def RemoteDomainsReplace(str: str):
    domReplace = ["static.matterport.com", "cdn-2.matterport.com", "cdn-1.matterport.com", "mp-app-prod.global.ssl.fastly.net", "events.matterport.com"]

    # str = str.replace('"https://static.matterport.com','`${window.location.origin}${window.location.pathname}` + "').replace('"https://cdn-2.matterport.com','`${window.location.origin}${window.location.pathname}` + "').replace('"https://cdn-1.matterport.com','`${window.location.origin}${window.location.pathname}` + "').replace('"https://mp-app-prod.global.ssl.fastly.net/','`${window.location.origin}${window.location.pathname}` + "').replace('"https://events.matterport.com/', '`${window.location.origin}${window.location.pathname}` + "')
    if CLA.getCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT):
        for dom in domReplace:
            str = str.replace(f"https://{dom}", "http://127.0.0.1:8080")

    return str


async def downloadCapture(pageid):
    global KNOWN_ACCESS_KEY, PROGRESS, RUN_ARGS_CONFIG_NAME
    makeDirs(pageid)
    alias = CLA.getCommandLineArg(CommandLineArg.ALIAS)
    if alias and not os.path.exists(alias):
        os.symlink(pageid, alias)
    os.chdir(pageid)
    ROOT_FILE_COPY = ["JSNetProxy.js"]
    for fl in ROOT_FILE_COPY:
        if not os.path.exists(fl):
            shutil.copy2(os.path.join(BASE_MATTERPORTDL_DIR, fl), fl)

    CLA.SaveToFile(RUN_ARGS_CONFIG_NAME)

    try:
        logging.basicConfig(filename="run_report.log", level=logging.DEBUG, format="%(asctime)s %(levelname)-8s %(message)s", datefmt="%Y-%m-%d %H:%M:%S", encoding="utf-8", force=True)
    except ValueError:
        logging.basicConfig(filename="run_report.log", level=logging.DEBUG, format="%(asctime)s %(levelname)-8s %(message)s", datefmt="%Y-%m-%d %H:%M:%S", force=True)

    if CLA.getCommandLineArg(CommandLineArg.DEBUG):
        makeDirs("debug")
    if CLA.getCommandLineArg(CommandLineArg.CONSOLE_LOG):
        logging.getLogger().addHandler(logging.StreamHandler())
    logging.debug("Started up a download run")
    page_root_dir = os.path.abspath(".")
    url = f"https://my.matterport.com/show/?m={pageid}"
    mainMsgLog(f"Downloading capture of {pageid} with base page... {url}")
    base_page_text = ""
    try:
        base_page_text = await downloadFileAndGetText("MAIN", True, url, "index.html", always_download=True)
        if CLA.getCommandLineArg(CommandLineArg.DEBUG):
            DebugSaveFile("base_page.html", base_page_text)  # noqa: E701

    except Exception as error:
        if "certificate verify failed" in str(error) or "SSL certificate problem" in str(error):
            raise TypeError(f"Error: {str(error)}. Have you tried running the Install Certificates.command (or similar) file in the python folder to install the normal root certs?") from error
        else:
            raise TypeError("First request error") from error

    staticbase = re.search(r'<base href="(https://static.matterport.com/.*?)">', base_page_text).group(1)  # type: ignore - may be None

    # threeMin = re.search(r"https://static.matterport.com/webgl-vendors/three/[a-z0-9\-_/.]*/three.min.js", base_page_text).group()  # type: ignore - may be None
    # dracoWasmWrapper = threeMin.replace("three.min.js", "libs/draco/gltf/draco_wasm_wrapper.js")
    # dracoDecoderWasm = threeMin.replace("three.min.js", "libs/draco/gltf/draco_decoder.wasm")
    # basisTranscoderWasm = threeMin.replace("three.min.js", "libs/basis/basis_transcoder.wasm")
    # basisTranscoderJs = threeMin.replace("three.min.js", "libs/basis/basis_transcoder.js")
    # webglVendors = [threeMin, dracoWasmWrapper, dracoDecoderWasm, basisTranscoderWasm, basisTranscoderJs]
    
    match = re.search(r'"(https://cdn-\d*\.matterport\.com/models/[a-z0-9\-_/.]*/)(?:[{}0-9a-z_/<>.~]+)([?]t=.*?)"', base_page_text.encode("utf-8", errors="ignore").decode("unicode-escape"))  # some non-english matterport pages have unicode escapes for even the generic url chars
    # print(match.group(1), match.group(2))
    if match:
        accessurl = f"{match.group(1)}~/{{filename}}{match.group(2)}"

    else:
        raise Exception(f"Can't find urls, try the main page: {url} in a browser to make sure it loads the model correctly")

    # get a valid access key, there are a few but this is a common client used one, this also makes sure it is fresh
    file_type_content = await GetTextOnlyRequest("MAIN", True, f"https://my.matterport.com/api/player/models/{pageid}/files?type=3")  # get a valid access key, there are a few but this is a common client used one, this also makes sure it is fresh
    GetOrReplaceKey(file_type_content, True)

    mainMsgLog("Downloading graph model data...")  # need the details one for advanced download
    await downloadGraphModels(pageid)

    if CLA.getCommandLineArg(CommandLineArg.ADVANCED_DOWNLOAD):
        await AdvancedAssetDownload(base_page_text)

    # Automatic redirect if GET param isn't correct
    forcedProxyBase = "window.location.origin"
    # forcedProxyBase='"http://127.0.0.1:9000"'
    injectedjs = 'if (window.location.search != "?m=' + pageid + '") { document.location.search = "?m=' + pageid + '"; };window._NoTilde=' + ("false" if CLA.getCommandLineArg(CommandLineArg.TILDE) else "true") + ";window._ProxyBase=" + forcedProxyBase + ";"
    content = base_page_text.replace(staticbase, ".")
    proxyAdd = ""
    if CLA.getCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT):
        content = RemoteDomainsReplace(content)
    else:
        content = re.sub(r"(?P<preDomain>src\s*=\s*[" '"])https?://[^/' '"]+/', r"\g<preDomain>", content, flags=re.IGNORECASE)
        proxyAdd = "<script blocking='render' src='JSNetProxy.js'></script>"

    content = validUntilFix(content)
    content = content.replace("<head>", f"<head><script>{injectedjs}</script>{proxyAdd}")
    with open(getModifiedName("index.html"), "w", encoding="UTF-8") as f:
        f.write(content)

    mainMsgLog("Downloading static files...")

    await downloadAssets(staticbase)
    # await downloadWebglVendors(webglVendors)
    # Patch showcase.js to fix expiration issue and some other changes for local hosting
    # patchShowcase()
    mainMsgLog("Downloading model info...")
    await downloadInfo(pageid)
    mainMsgLog("Downloading plugins...")
    await downloadPlugins(pageid)
    mainMsgLog("Downloading images...")
    try:
        await downloadPics(pageid)
    except Exception:
        mainMsgLog("Skip downloading images due to error")
    mainMsgLog("Downloading attachments...")
    await downloadAttachments()
    mainMsgLog("Downloading plugins attachments...")
    await downloadPluginAttachments()
    mainMsgLog("Downloading Floor plans assets...")
    await downloadFloorplansAssets()
    mainMsgLog("Patch Graphs...")
    await patchGraphs("api/mp/models", pageid)
    if CLA.getCommandLineArg(CommandLineArg.MAIN_ASSET_DOWNLOAD):
        mainMsgLog("Downloading primary model assets...")
        try:
            await downloadMainAssets(pageid, accessurl)
        except Exception:
            mainMsgLog("Skip downloading primary model assets due to error")
    os.chdir(page_root_dir)
    open("api/v1/event", "a").close()
    mainMsgLog(f"Done, {PROGRESS}!")


async def AdvancedAssetDownload(base_page_text: str):
    ADV_CROP_FETCH = [{"start": "width=512&crop=1024,1024,", "increment": "0.5"}, {"start": "crop=512,512,", "increment": "0.25"}]
    mainMsgLog("Doing advanced download of dollhouse/floorplan data...")
    # Started to parse the modeldata further.  As it is error prone tried to try catch silently for failures. There is more data here we could use for example:
    # queries.GetModelPrefetch.data.model.locations[X].pano.skyboxes[Y].tileUrlTemplate
    # queries.GetModelPrefetch.data.model.locations[X].pano.skyboxes[Y].urlTemplate
    # queries.GetModelPrefetch.data.model.locations[X].pano.resolutions[Y] <--- has the resolutions they offer for this one
    # goal here is to move away from some of the access url hacks, but if we are successful on try one won't matter:)
    EnableDisableKeyReplacement(False)

    try:
        base_node: Any = None  # lets try to use this now first seems to be more accurate the precache key can be invalid in comparison
        base_cache_node: Any = None
        base_node_snapshots: Any = None
        try:
            with open("api/mp/models/graph_GetModelDetails.json", "r", encoding="UTF-8") as f:
                graphModelDetailsJson = json.loads(f.read())
                base_node = graphModelDetailsJson["data"]["model"]
        except Exception as e:
            logging.exception(f"AdvancedAssetDownload: Unable to open graph model details output json something probably wrong.....: {e}")

        try:
            with open("api/mp/models/graph_GetSnapshots.json", "r", encoding="UTF-8") as f:
                graphModelSnapshotsJson = json.loads(f.read())
                base_node_snapshots = graphModelSnapshotsJson["data"]["model"]
        except Exception:
            logging.exception("Unable to open graph model for snapshots output json something probably wrong.....")

        match = re.search(r"window.MP_PREFETCHED_MODELDATA = (\{.+?\}\}\});", base_page_text)
        preload_json_str = ""
        if not match:
            match = re.search(r"window.MP_PREFETCHED_MODELDATA = parseJSON\((\"\{.+?\}\}\}\")\);", base_page_text)  # this happens for extra unicode encoded pages
            preload_json_str = json.loads(match.group(1))
        else:
            preload_json_str = match.group(1)

        if match:
            preload_json = json.loads(preload_json_str)  # in theory this json should be similar to GetModelDetails, sometimes it is a bit different so we may want to switch
            base_cache_node = preload_json["queries"]["GetModelPrefetch"]["data"]["model"]

        if CLA.getCommandLineArg(CommandLineArg.DEBUG):
            DebugSaveFile("advanced_model_data_extracted.json", json.dumps(base_cache_node, indent="\t"))  # noqa: E701
            DebugSaveFile("advanced_model_data_from_GetModelDetails.json", json.dumps(base_node, indent="\t"))  # noqa: E701
            DebugSaveFile("advanced_model_data_from_GetSnapshots.json", json.dumps(base_node_snapshots, indent="\t"))  # noqa: E701

        if not base_cache_node:
            base_cache_node = base_node
        if not base_node:
            base_node = base_cache_node
        if "locations" not in base_node:  # the query doesnt get locations back but the cahce does have it
            base_node["locations"] = base_cache_node["locations"]

        toDownload: list[AsyncDownloadItem] = []
        if CLA.getCommandLineArg(CommandLineArg.DEBUG):
            mainMsgLog(f'AdvancedDownload photos: {len(base_node_snapshots["assets"]["photos"])} meshes: {len(base_node["assets"]["meshes"])}, locations: {len(base_node["locations"])}, tileset indexes: {len(base_node["assets"]["tilesets"])}, textures: {len(base_node["assets"]["textures"])}, ')

        for mesh in base_node["assets"]["meshes"]:
            toDownload.append(AsyncDownloadItem("ADV_MODEL_MESH", "50k" not in mesh["url"], mesh["url"], urlparse(mesh["url"]).path[1:]))  # not expecting the non 50k one to work but mgiht as well try

        for photo in base_node_snapshots["assets"]["photos"]:
            toDownload.append(AsyncDownloadItem("ADV_MODEL_IMAGES", True, photo["presentationUrl"], urlparse(photo["presentationUrl"]).path[1:]))

        # Download GetModelPrefetch.data.model.locations[X].pano.skyboxes[Y].urlTemplate
        for location in base_node["locations"]:
            for skybox in location["pano"]["skyboxes"]:
                try:
                    for face in range(6):
                        skyboxUrlTemplate = skybox["urlTemplate"].replace("<face>", f"{face}")
                        toDownload.append(AsyncDownloadItem("ADV_SKYBOX", False, skyboxUrlTemplate, urlparse(skyboxUrlTemplate).path[1:]))
                    for variant in getVariants():
                        orig_tileUrlTemplate = skybox['tileUrlTemplate']
                        skyboxtileUrl = re.sub(r'[^/]+_face<face>_<x>_<y>\.jpg', variant, orig_tileUrlTemplate)
                        toDownload.append(AsyncDownloadItem("SKYBOXEES_WITH_OVERLAY", False, skyboxtileUrl, urlparse(skyboxtileUrl).path[1:]))
                except:
                    pass

        mainMsgLog("Going to download tileset 3d asset models")
        # Download Tilesets
        for tileset in base_node["assets"]["tilesets"]:  # normally just one tileset
            tilesetUrl = tileset["url"]
            tilesetUrlTemplate: str = tileset["urlTemplate"]
            tilesetUrlTemplate = await getNewAccessUrl(pageId, tilesetUrlTemplate, "tilesets")
            if "<file>" not in tilesetUrlTemplate:  # the graph details does have it but the cached data does not
                tilesetUrlTemplate = tilesetUrlTemplate.replace("?", "<file>?")
            tilesetBaseFile = urlparse(tilesetUrl).path[1:]
            try:
                # print(tilesetUrl)
                # print("1")
                tileSetBytes = await downloadFileAndGetText("ADV_TILESET", False, tilesetUrl, tilesetBaseFile, isBinary=True)
                # print("2")
                tileSetText = tileSetBytes.decode("utf-8", "ignore")
                # tileSetText = validUntilFix(tileSetText)
                # with open(getModifiedName(tilesetBaseFile), "w", encoding="UTF-8") as f:
                # f.write(tileSetText)

                uris = re.findall(r'"uri":"(.+?)"', tileSetText)  # a bit brutish to extract rather than just walking the json
                # print(f"URIS: {uris}")
                uris.sort()

                for uri in uris:
                    url = tilesetUrlTemplate.replace("<file>", uri)
                    try:
                        # print(url)
                        chunkBytes = await downloadFileAndGetText("ADV_TILESET_GLB", False, url, urlparse(url).path[1:], isBinary=True)
                        chunkText = chunkBytes.decode("utf-8", "ignore")
                        chunks = re.findall(r"(lod[0-9]_[a-zA-Z0-9-_]+\.(jpg|ktx2))", chunkText)
                        # print("Found chunks: ",chunks)
                        chunks.sort()
                        for ktx2 in chunks:
                            chunkUri = f"{uri[:2]}{ktx2[0]}"
                            chunkUrl = tilesetUrlTemplate.replace("<file>", chunkUri)
                            toDownload.append(AsyncDownloadItem("ADV_TILESET_TEXTURE", False, chunkUrl, urlparse(chunkUrl).path[1:]))

                    except:
                        raise
            except:
                raise
            # mainMsgLog("Starting get mesh_tiles")
            for file in range(6):
                mainMsgLog(f"File: {file}")
                try:
                    tileseUrlTemplate = tilesetUrlTemplate.replace("<file>", f"{file}.json")
                    # print(tileseUrlTemplate)
                    getFileText = await downloadFileAndGetText("ADV_TILESET_JSON", False, tileseUrlTemplate, urlparse(tileseUrlTemplate).path[1:])
                    # print(getFileText)
                    fileUris = re.findall(r'"uri":"(.*?)"', getFileText)
                    # print(fileUris)
                    fileUris.sort()
                    for fileuri in fileUris:
                        fileUrl = tilesetUrlTemplate.replace("<file>", fileuri)
                        try:
                            toDownload.append(AsyncDownloadItem("ADV_TILESET_EXTRACT", False, fileUrl, urlparse(fileUrl).path[1:]))
                        except:
                            pass

                except:
                    pass

        for texture in base_node["assets"]["textures"]:
            try:  # on first exception assume we have all the ones needed so cant use array download as need to know which fails (other than for crops)
                texture_url = await getNewAccessUrl(pageId, texture["urlTemplate"], "textures")
                for i in range(1000):
                    full_text_url = texture_url.replace("<texture>", f"{i:03d}")
                    crop_to_do = []
                    if texture["quality"] == "high":
                        crop_to_do = ADV_CROP_FETCH
                    for crop in crop_to_do:
                        for x in list(drange(0, 1, decimal.Decimal(crop["increment"]))):
                            for y in list(drange(0, 1, decimal.Decimal(crop["increment"]))):
                                xs = f"{x}"
                                ys = f"{y}"
                                if xs.endswith(".0"):
                                    xs = xs[:-2]
                                if ys.endswith(".0"):
                                    ys = ys[:-2]
                                complete_add = f'{crop["start"]}x{xs},y{ys}'
                                complete_add_file = complete_add.replace("&", "_")
                                toDownload.append(AsyncDownloadItem("ADV_TEXTURE_CROPPED", False, full_text_url + "&" + complete_add, urlparse(full_text_url).path[1:] + complete_add_file + ".jpg"))  # failures here ok we dont know all teh crops that exist, so we can still use the array downloader
                    try:
                        await downloadFile("ADV_TEXTURE_FULL", True, full_text_url, urlparse(full_text_url).path[1:])
                    except:
                        break
            except Exception:
                logging.exception("Adv download texture have exception")
        mainMsgLog("Downloading textures and previews for tileset 3d models")
        await AsyncArrayDownload(toDownload)
    except Exception:
        logging.exception("Adv download general had exception of")
        if CLA.getCommandLineArg(CommandLineArg.DEBUG):
            raise
        else:
            pass
    EnableDisableKeyReplacement(True)


async def initiateDownload(url):
    async with OUR_SESSION:
        await downloadCapture(getPageId(url))


def getPageId(url):
    return url.split("m=")[-1].split("&")[0]


class OurSimpleHTTPRequestHandler(SimpleHTTPRequestHandler):
    def send_error(self, code, message=None, explain=None):
        if code == 404:
            logging.warning(f"404 error: {self.path} may not be downloading everything right")
        SimpleHTTPRequestHandler.send_error(self, code, message, explain)

    def log_request(self, code='-', size='-'):
        if CLA.getCommandLineArg(CommandLineArg.QUIET) and code == 200:
            return
        SimpleHTTPRequestHandler.log_request(self,code,size)

    def end_headers(self):
        self.send_my_headers()
        SimpleHTTPRequestHandler.end_headers(self)

    def do_OPTIONS(self):
        self.send_response(200)
        self.end_headers()

    def send_my_headers(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "*")
        self.send_header("Access-Control-Allow-Headers", "*")
        if self.isPotentialModifiedFile():
            self.send_header("Cache-Control", "no-cache, no-store, must-revalidate")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")

    def getRawPath(self):
        raw_path, _, query = self.path.partition("?")
        return raw_path

    def getQuery(self):
        raw_path, _, query = self.path.partition("?")
        return query

    def do_GET(self):
        global BASE_MATTERPORTDL_DIR
        redirect_msg = None
        orig_request = self.path
        if not CLA.getCommandLineArg(CommandLineArg.TILDE):
            self.path = self.path.replace("~", "_")

        orig_raw_path = raw_path = self.getRawPath()
        query = self.getQuery()

        if raw_path.endswith("/"):
            raw_path += "index.html"

        if raw_path.startswith("/JSNetProxy.js"):
            logging.info("Using our javascript network proxier")
            self.send_response(200)
            self.end_headers()
            with open(os.path.join(BASE_MATTERPORTDL_DIR, "JSNetProxy.js"), "r", encoding="UTF-8") as f:
                self.wfile.write(f.read().encode("utf-8"))
                return

        if raw_path.startswith("/locale/messages/strings_") and not os.path.exists(f".{raw_path}"):
            redirect_msg = "original request was for a locale we do not have downloaded"
            raw_path = "/locale/strings.json"

        if "crop=" in query and raw_path.endswith(".jpg"):
            query_args = urllib.parse.parse_qs(query)
            crop_addition = query_args.get("crop", None)
            if crop_addition is not None:
                crop_addition = f"crop={crop_addition[0]}"
            else:
                crop_addition = ""

            width_addition = query_args.get("width", None)
            if width_addition is not None:
                width_addition = f"width={width_addition[0]}_"
            else:
                width_addition = ""
            test_path = raw_path + width_addition + crop_addition + ".jpg"
            if os.path.exists(f".{test_path}"):
                raw_path = test_path
                redirect_msg = "dollhouse/floorplan texture request that we have downloaded, better than generic texture file"

        if raw_path != orig_raw_path:
            self.path = raw_path
        if self.isPotentialModifiedFile():
            posFile = getModifiedName(self.path)
            if os.path.exists(posFile[1:]):
                self.path = posFile
                redirect_msg = "modified version exists"

        if redirect_msg is not None or orig_request != self.path:
            logging.info(f"Redirecting {orig_request} => {self.path} as {redirect_msg}")
        SimpleHTTPRequestHandler.do_GET(self)

    def isPotentialModifiedFile(self):
        posModifiedExt = ["js", "json", "html"]
        raw_path = self.getRawPath()
        for ext in posModifiedExt:
            if raw_path.endswith(f".{ext}"):
                return True
        return False

    def do_POST(self):
        post_msg = None
        logLevel = logging.INFO
        try:
            if urlparse(self.path).path == "/api/mp/models/graph":
                self.send_response(200)
                self.end_headers()
                content_len = int(self.headers.get("content-length") or "0")
                post_body = self.rfile.read(content_len).decode("utf-8")
                json_body = json.loads(post_body)
                option_name = json_body["operationName"]
                if option_name in GRAPH_DATA_REQ:
                    file_path = f"api/mp/models/graph_{option_name}.json"
                    if os.path.exists(file_path):
                        with open(file_path, "r", encoding="UTF-8") as f:
                            self.wfile.write(f.read().encode("utf-8"))
                            post_msg = f"graph of operationName: {option_name} we are handling internally"
                            return
                    else:
                        logLevel = logging.WARNING
                        post_msg = f"graph for operationName: {option_name} we don't know how to handle, but likely could add support, returning empty instead. If you get an error this may be why (include this message in bug report)."

                self.wfile.write(bytes('{"data": "empty"}', "utf-8"))
                return
        except Exception as error:
            logLevel = logging.ERROR
            post_msg = f"Error trying to handle a post request of: {str(error)} this should not happen"
            pass
        finally:
            if post_msg is not None:
                logging.log(logLevel, f"Handling a post request on {self.path}: {post_msg}")

        self.do_GET()  # just treat the POST as a get otherwise:)

    def guess_type(self, path):
        res = SimpleHTTPRequestHandler.guess_type(self, path)
        if res == "text/html":
            return "text/html; charset=UTF-8"
        return res


GRAPH_DATA_REQ = {}
OUR_SESSION: requests.AsyncSession
MAX_TASKS_SEMAPHORE = asyncio.Semaphore(MAX_CONCURRENT_TASKS)
RUN_ARGS_CONFIG_NAME = "run_args.json"


def openDirReadGraphReqs(path, pageId):
    for root, dirs, filenames in os.walk(path):
        for file in filenames:
            lfile = file.lower()
            if not lfile.startswith("get") or not lfile.endswith(".json"): #fixes evil osx files
                continue
            with open(os.path.join(root, file), "r", encoding="UTF-8") as f:
                if "modified" in file:
                    continue
                GRAPH_DATA_REQ[file.replace(".json", "")] = f.read().replace("[MATTERPORT_MODEL_ID]", pageId)


def SetupSession(use_proxy, proxy_list=""):
    global OUR_SESSION, MAX_CONCURRENT_REQUESTS, PROXY_LIST, PROXY_INDEX
    PROXY_LIST = parse_proxy_list(proxy_list) or parse_proxy_list(use_proxy)
    PROXY_INDEX = 0
    if PROXY_LIST:
        logging.info(f"Configured {len(PROXY_LIST)} proxy/proxies")
    OUR_SESSION = requests.AsyncSession(impersonate="chrome", max_clients=MAX_CONCURRENT_REQUESTS, verify=CLA.getCommandLineArg(CommandLineArg.VERIFY_SSL), headers={"Referer": "https://my.matterport.com/", "x-matterport-application-name": "showcase", "User-Agent": "Mozilla/5.0", "Accept": "*/*"})


def RegisterWindowsBrowsers():
    """Read the installed browsers from the Windows registry."""
    # https://github.com/python/cpython/issues/52479
    import winreg

    with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"Software\Clients\StartMenuInternet") as hkey:
        i = 0
        while True:
            try:
                subkey = winreg.EnumKey(hkey, i)
                i += 1
            except OSError as e:
                if e.winerror != 259:  # ERROR_NO_MORE_ITEMS
                    raise
                break
            try:
                name = winreg.QueryValue(hkey, subkey)
                if not name or not isinstance(name, str):
                    name = subkey
            except OSError:
                name = subkey
            try:
                cmd = winreg.QueryValue(hkey, rf"{subkey}\shell\open\command")
                cmd = cmd.strip('"')
                os.stat(cmd)
            except (OSError, AttributeError, TypeError, ValueError):
                cmd = ""
            name = name.replace("Google ", "").replace("Mozilla ", "").replace("Microsoft ", "")  # emulate stock names
            webbrowser.register(name, None, webbrowser.GenericBrowser(cmd))


CommandLineArg = Enum("CommandLineArg", ["ADVANCED_DOWNLOAD", "PROXY", "PROXY_LIST", "VERIFY_SSL", "DEBUG", "CONSOLE_LOG", "BRUTE_JS", "TILDE", "BASE_FOLDER", "ALIAS", "DOWNLOAD", "MAIN_ASSET_DOWNLOAD", "MANUAL_HOST_REPLACEMENT", "ALWAYS_DOWNLOAD_GRAPH_REQS","QUIET", "HELP", "ADV_HELP", "AUTO_SERVE"])
ArgAppliesTo = Enum("ArgAppliesTo", ["DOWNLOAD", "SERVING", "BOTH"])


@dataclass
class CLA:
    arg: CommandLineArg
    description: str
    hasValue: bool
    itemValueHelpDisplay: str
    defaultValue: Any
    currentValue: Any
    hidden: bool
    allow_saving: bool
    applies_to: ArgAppliesTo
    all_args: ClassVar[list[CLA]] = []
    orig_args: ClassVar[list[str]] = []  # we store them so we can reparse them after a config load
    value_cache: ClassVar[dict[CommandLineArg, Any]] = {}  # faster lookup

    @staticmethod
    def addCommandLineArg(arg: CommandLineArg, description: str, defaultValue: Any, itemValueHelpDisplay: str = "", hidden=False, allow_saved=True, applies_to=ArgAppliesTo.DOWNLOAD):
        """itemValueHelpDisplay is the name to show in help for after the --arg   ie for --proxy '127.0.0.1:8080'"""
        cla = CLA(arg=arg, currentValue=defaultValue, defaultValue=defaultValue, description=description, hasValue=itemValueHelpDisplay != "", itemValueHelpDisplay=itemValueHelpDisplay, hidden=hidden, allow_saving=allow_saved, applies_to=applies_to)
        if len(CLA.orig_args) == 0:
            CLA.orig_args = sys.argv.copy()
        for i in range(len(sys.argv) - 1, -1, -1):
            isNegativeName = sys.argv[i] == f"--no-{cla.argConsoleName()}"
            if sys.argv[i] == f"--{cla.argConsoleName()}" or isNegativeName:
                sys.argv.pop(i)
                if cla.hasValue and not isNegativeName:
                    sys.argv.pop(i)
        CLA.all_args.append(cla)

    @staticmethod
    def parseArgs():
        CLA.value_cache = {}
        for i in range(1, len(CLA.orig_args)):
            for cla in CLA.all_args:
                isNegativeName = CLA.orig_args[i] == f"--no-{cla.argConsoleName()}"
                if CLA.orig_args[i] == f"--{cla.argConsoleName()}" or isNegativeName:
                    if cla.hasValue:
                        cla.currentValue = CLA.orig_args[i + 1] if not isNegativeName else ""
                    else:
                        cla.currentValue = not isNegativeName

    def argConsoleName(self):
        return self.arg.name.replace("_", "-").lower()

    @staticmethod
    def LoadFromFile(file: str):
        with open(file, "r", encoding="UTF-8") as f:
            config = json.loads(f.read())
            for arg in CLA.all_args:
                if arg.arg.name in config:
                    arg.currentValue = config[arg.arg.name]

    @staticmethod
    def SaveToFile(file: str):
        config: dict[str, Any] = {}
        for arg in CLA.all_args:
            if arg.allow_saving:
                config[arg.arg.name] = arg.currentValue
        with open(file, "w") as the_file:
            the_file.write(json.dumps(config, indent="\t"))

    @staticmethod
    def getUsageStr(indent=2, forServerNotDownload=False):
        ret = ""
        for arg in CLA.all_args:
            noprefix = ""
            if arg.hidden and not CLA.getCommandLineArg(CommandLineArg.ADV_HELP):
                continue
            if CLA.getCommandLineArg(CommandLineArg.ADV_HELP) and not arg.hidden:
                continue
            if forServerNotDownload:
                if arg.applies_to == ArgAppliesTo.DOWNLOAD:
                    continue
            elif arg.applies_to == ArgAppliesTo.SERVING:
                continue

            desc = arg.description

            if arg.currentValue:
                if not arg.hasValue:
                    noprefix = "no-"
                    desc = f"disables: {desc}"
                else:
                    desc = f"{desc} currently: {arg.currentValue}"

            for _ in range(indent):
                ret += "\t"
            ret += f"--{noprefix}{arg.argConsoleName()} {arg.itemValueHelpDisplay} -- {desc}\n"
        return ret.rstrip()

    @staticmethod
    def getCommandLineArg(arg: CommandLineArg):
        if arg in CLA.value_cache:
            return CLA.value_cache[arg]
        cla = next(filter(lambda c: c.arg == arg, CLA.all_args), None)
        if not cla:
            raise Exception(f"Invalid command line arg requested???: {arg}")
        CLA.value_cache[arg] = cla.currentValue
        return cla.currentValue


DEFAULTS_JSON_FILE = "defaults.json"
if __name__ == "__main__":
    CLA.addCommandLineArg(CommandLineArg.BASE_FOLDER, "folder to store downloaded models in (or serve from)", "./downloads", itemValueHelpDisplay="dir", allow_saved=False, applies_to=ArgAppliesTo.BOTH)
    CLA.addCommandLineArg(CommandLineArg.BRUTE_JS, "downloading the range of matterports many JS files numbered 1->999.js, through trying them all rather than just the ones we know", False)
    CLA.addCommandLineArg(CommandLineArg.PROXY, "using web proxy specified for all requests", "", "127.0.0.1:8866", allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.PROXY_LIST, "using and rotating through proxies from a comma/space separated list or a file path", "", "proxy1:port,proxy2:port", allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.TILDE, "allowing tildes on file paths, likely must be disabled for Apple/Linux, should be enabled during capture run", sys.platform == "win32")
    CLA.addCommandLineArg(CommandLineArg.ALIAS, "create an alias symlink for the download with this name, does not override any existing (can be used when serving)", "", itemValueHelpDisplay="name")
    CLA.addCommandLineArg(CommandLineArg.ADVANCED_DOWNLOAD, "downloading advanced assets enables things like skyboxes, dollhouse, floorplan layouts", True)
    CLA.addCommandLineArg(CommandLineArg.DEBUG, "debug mode enables select debug output to console or the debug/ folder mostly for developers", False, allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.CONSOLE_LOG, "showing all log messages in the console rather than just the log file, very spammy", False, allow_saved=False)

    CLA.addCommandLineArg(CommandLineArg.DOWNLOAD, "Download items (without this it just does post download actions)", True, hidden=True, allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.VERIFY_SSL, "SSL verification, mostly useful for proxy situations", True, allow_saved=False, hidden=True)
    CLA.addCommandLineArg(CommandLineArg.MAIN_ASSET_DOWNLOAD, "Primary asset downloads (normally biggest part of the download)", True, hidden=True, allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.ALWAYS_DOWNLOAD_GRAPH_REQS, "Always download/make graphql requests, a good idea as they have important keys", True, hidden=True, allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.MANUAL_HOST_REPLACEMENT, "Use old style replacement of matterport URLs rather than the JS proxy, this likely only works if hosted on port 8080 after", False, hidden=True)

    CLA.addCommandLineArg(CommandLineArg.QUIET, "Only show failure log message items when serving", False, applies_to=ArgAppliesTo.SERVING)
    CLA.addCommandLineArg(CommandLineArg.AUTO_SERVE, "Used to automatically start the server hosting a specific file, see README for details", "", "page_id_or_alias|host|port|what-browser", applies_to=ArgAppliesTo.SERVING, hidden=True)

    CLA.addCommandLineArg(CommandLineArg.HELP, "", False, hidden=True, allow_saved=False)
    CLA.addCommandLineArg(CommandLineArg.ADV_HELP, "Show advanced command line options normally hidden, not recommended for most users", False, hidden=False, allow_saved=False, applies_to=ArgAppliesTo.BOTH)
    CLA.parseArgs()
    baseDir = CLA.getCommandLineArg(CommandLineArg.BASE_FOLDER)
    browserLaunch = ""
    defaults_full_path = os.path.join(BASE_MATTERPORTDL_DIR, DEFAULTS_JSON_FILE)
    if os.path.exists(defaults_full_path):
        CLA.LoadFromFile(defaults_full_path)
        autoServe = CLA.getCommandLineArg(CommandLineArg.AUTO_SERVE)
        if autoServe:
            arr = autoServe.split("|")
            if len(arr) > 2:
                if len(arr) == 4:
                    browserLaunch = arr.pop()
                arr.insert(0, "matterport-dl.py")
                sys.argv = arr

    SetupSession(CLA.getCommandLineArg(CommandLineArg.PROXY), CLA.getCommandLineArg(CommandLineArg.PROXY_LIST))
    pageId = ""
    if len(sys.argv) > 1:
        pageId = getPageId(sys.argv[1])

    isServerRun = len(sys.argv) == 4
    if not os.path.exists(os.path.join(baseDir, pageId)) and os.path.exists(pageId) and isServerRun:  # allow old rooted pages to still be served
        baseDir = "./"
    else:
        makeDirs(baseDir)
        os.chdir(baseDir)

    existingConfigFile = os.path.join(pageId, RUN_ARGS_CONFIG_NAME)
    if os.path.exists(existingConfigFile):
        try:
            CLA.LoadFromFile(existingConfigFile)
            CLA.parseArgs()
        except:
            pass
    openDirReadGraphReqs(os.path.join(BASE_MATTERPORTDL_DIR, "graph_posts"), pageId)
    if len(sys.argv) == 2 and not CLA.getCommandLineArg(CommandLineArg.HELP) and not CLA.getCommandLineArg(CommandLineArg.ADV_HELP):
        asyncio.run(initiateDownload(pageId))

    elif len(sys.argv) == 4 and not CLA.getCommandLineArg(CommandLineArg.HELP) and not CLA.getCommandLineArg(CommandLineArg.ADV_HELP):
        os.chdir(getPageId(pageId))
        try:
            logging.basicConfig(filename="server.log", encoding="utf-8", level=logging.DEBUG, format="%(asctime)s %(levelname)-8s %(message)s", datefmt="%Y-%m-%d %H:%M:%S", force=True)
        except ValueError:
            logging.basicConfig(filename="server.log", level=logging.DEBUG, format="%(asctime)s %(levelname)-8s %(message)s", datefmt="%Y-%m-%d %H:%M:%S", force=True)
        logging.info("Server started up")
        url = "http://" + sys.argv[2] + ":" + sys.argv[3]
        print("View in browser: " + url)
        httpd = HTTPServer((sys.argv[2], int(sys.argv[3])), OurSimpleHTTPRequestHandler)
        if browserLaunch:
            print(f"Going to try and launch browser type: {browserLaunch}")
            import webbrowser
            if sys.platform == "win32":
                RegisterWindowsBrowsers()
            webbrowser.get(browserLaunch).open_new_tab(url)
        httpd.serve_forever()
    else:
        print("Usage:\n\tFirst download the digital twin: matterport-dl.py [url_or_page_id]\n\tThen launch the server 'matterport-dl.py [url_or_page_id_or_alias] 127.0.0.1 8080' and open http://127.0.0.1:8080 in a browser\n\tThe following options apply to the download run options:")
        print(CLA.getUsageStr())
        print("\tServing options:")
        print(CLA.getUsageStr(forServerNotDownload=True))
        print("\tAny option can have a no prefix added (or removed if already has) to invert the option,  ie --no-proxy disables a proxy if one was enabled.  --no-advanced-download disables the default enabled advanced download.")
