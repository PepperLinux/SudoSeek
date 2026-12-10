# SudoSeek Engine
# 2026
# Version: v0.3 Beta (web build)
#
# Runs in the browser (Pyodide). index.html loads this file from
# raw.githubusercontent.com. Visitors install nothing.
#
# Searches the word index made by build_index.py (stored on the "search-data"
# branch), so only the few files matching your words are downloaded, and each is
# saved in the browser so it is never downloaded twice.
#
# The C engine is unchanged and ranks the exact-phrase matches. It is compiled
# ahead of time to WebAssembly (WASM_B64 at the bottom of this file).
# Only if you EDIT the C code, rebuild once with clang + lld:
#     python3 web_build.py
 
import asyncio
import base64
import difflib
import gzip
import hashlib
import heapq
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
import zlib
from array import array
from itertools import accumulate
 
C_SRC = r"""
#include <ctype.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
 
#define MAX_PATS 64
#define MAX_STATES 1026
#define ALPHA 256
 
typedef struct {
    int next[MAX_STATES][ALPHA];
    int fail[MAX_STATES];
    uint32_t out_mask[MAX_STATES];
    uint32_t weights[MAX_PATS];
    int states;
    int npats;
} AC;
 
static AC *g_ac = NULL;
 
void ac_reset(void) {
    if (!g_ac) g_ac = (AC *)calloc(1, sizeof(AC));
    memset(g_ac, 0, sizeof(AC));
    g_ac->states = 1;
}
 
int ac_add(const char *pat, uint32_t weight) {
    if (!g_ac || !pat || !*pat || g_ac->npats >= MAX_PATS) return 0;
    int pid = g_ac->npats++;
    g_ac->weights[pid] = weight;
    int s = 0;
    for (const char *p = pat; *p; ++p) {
        uint8_t c = (uint8_t)tolower((unsigned char)*p);
        if (g_ac->next[s][c] == 0) {
            if (g_ac->states >= MAX_STATES) return 0;
            g_ac->next[s][c] = g_ac->states++;
        }
        s = g_ac->next[s][c];
    }
    g_ac->out_mask[s] |= (1u << pid);
    return 1;
}
 
void ac_compile(void) {
    if (!g_ac) return;
    int *q = (int *)malloc((size_t)(g_ac->states + 2) * sizeof(int));
    int h = 0, t = 0;
    for (int c = 0; c < ALPHA; ++c) {
        int s = g_ac->next[0][c];
        if (s) {
            g_ac->fail[s] = 0;
            q[t++] = s;
        }
    }
    while (h < t) {
        int u = q[h++];
        int f = g_ac->fail[u];
        g_ac->out_mask[u] |= g_ac->out_mask[f];
        for (int c = 0; c < ALPHA; ++c) {
            int v = g_ac->next[u][c];
            if (v) {
                g_ac->fail[v] = g_ac->next[f][c];
                q[t++] = v;
            } else {
                g_ac->next[u][c] = g_ac->next[f][c];
            }
        }
    }
    free(q);
}
 
static uint32_t score_slice(const uint8_t *buf, size_t len) {
    if (!g_ac || !buf || len == 0) return 0;
    int s = 0;
    uint32_t seen = 0;
    uint32_t total = 0;
    for (size_t i = 0; i < len; ++i) {
        uint8_t c = (uint8_t)tolower(buf[i]);
        s = g_ac->next[s][c];
        uint32_t m = g_ac->out_mask[s];
        if (m) {
            seen |= m;
            while (m) {
                uint32_t lsb = m & (0u - m);
                int pid = __builtin_ctz(lsb);
                total += g_ac->weights[pid];
                m ^= lsb;
            }
        }
    }
    return total + (uint32_t)__builtin_popcount(seen) * 20u;
}
 
uint32_t ac_score_buf(const uint8_t *buf, size_t len) {
    return score_slice(buf, len);
}
 
int ac_find_hit_lines(const uint8_t *buf, size_t len, int32_t *starts, int32_t *ends, uint32_t *scores, int max_hits) {
    if (!g_ac || !buf || len == 0 || max_hits <= 0) return 0;
    if (score_slice(buf, len) == 0) return 0;
    int count = 0;
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end && count < max_hits) {
        const uint8_t *nl = (const uint8_t *)memchr(p, '\n', (size_t)(end - p));
        const uint8_t *le = nl ? nl : end;
        while (le > p && (le[-1] == '\r' || le[-1] == ' ' || le[-1] == '\t')) --le;
        size_t llen = (size_t)(le - p);
        if (llen > 0) {
            uint32_t sc = score_slice(p, llen);
            if (sc > 0) {
                starts[count] = (int32_t)(p - buf);
                ends[count] = (int32_t)(le - buf);
                scores[count] = sc;
                count++;
            }
        }
        p = nl ? (nl + 1) : end;
    }
    return count;
}
"""
 
# The few libc functions the engine uses (WebAssembly has no libc of its own).
SHIM_SRC = r"""
#include <stddef.h>
#include <stdint.h>
extern unsigned char __heap_base;
static uintptr_t top, last;
static void reserve(uintptr_t end) {
    uintptr_t have = __builtin_wasm_memory_size(0) * 65536u;
    if (end > have && __builtin_wasm_memory_grow(0, (end - have + 65535u) / 65536u) == (size_t)-1) __builtin_trap();
}
void *malloc(size_t n) {
    if (!top) top = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
    last = top;
    top += (n + 15u) & ~(size_t)15u;
    reserve(top);
    return (void *)last;
}
void free(void *p) { if ((uintptr_t)p == last) top = last; }
void *memset(void *d, int c, size_t n) { unsigned char *p = d; while (n--) *p++ = (unsigned char)c; return d; }
void *calloc(size_t a, size_t b) { void *p = malloc(a * b); memset(p, 0, a * b); return p; }
void *memchr(const void *s, int c, size_t n) {
    const unsigned char *p = s;
    for (; n; --n, ++p) if (*p == (unsigned char)c) return (void *)p;
    return 0;
}
int tolower(int c) { return (c >= 'A' && c <= 'Z') ? c + 32 : c; }
/* Scratch space above the heap for the data JavaScript hands to the engine. */
void *wb_scratch(size_t n) {
    if (!top) top = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
    reserve(top + n);
    return (void *)top;
}
"""
SHIM_HEADERS = {'ctype.h': 'int tolower(int c);\n', 'stdlib.h': '#include <stddef.h>\nvoid *malloc(size_t n);\nvoid *calloc(size_t a, size_t b);\nvoid free(void *p);\n', 'string.h': '#include <stddef.h>\nvoid *memset(void *d, int c, size_t n);\nvoid *memchr(const void *s, int c, size_t n);\n'}
 
DATA = "https://raw.githubusercontent.com/PepperLinux/SudoSeek/search-data/"
TOP_K = 15
CANDIDATES = 30  # best index matches that the C engine re-ranks
 
BANNER = (
    "             ############################      \n"
    "          ##################################   \n"
    "         ####################################  \n"
    "        ###################################### \n"
    "       ########################################\n"
    "       ########################################\n"
    "       ########################################\n"
    "       ########################################\n"
    "       #########################      #########\n"
    "       #####  ################  ######  #######\n"
    "       #######  #############  #  #####  ######\n"
    "       #########  ###########  ########  ######\n"
    "       ###########  #########  ########  ######\n"
    "       #########  ############  ######  #######\n"
    "       #######  ################       ########\n"
    "       #####  ########      ###########  ######\n"
    "       ################################  #### \n"
    "         ################################  ##  \n"
    "          ##################################   \n"
    "             ############################      \n"
    "\n"
    " ======================================================\n"
    " ####             ##         ####                ##\n"
    "##  ##            ##        ##  ##               ##\n"
    "##     ##  ##  #####  ####  ##      ####   ####  ##  ##\n"
    " ####  ##  ## ##  ## ##  ##  ####  ##  ## ##  ## ## ##\n"
    "    ## ##  ## ##  ## ##  ##     ## ###### ###### ####\n"
    "##  ## ##  ## ##  ## ##  ## ##  ## ##     ##     ## ##\n"
    " ####   ####   #####  ####   ####   ####   ####  ##  ##\n"
    " ======================================================\n"
)
 
 
# ---------------------------------------------------------------- shared with build_index.py
 
WORD = re.compile(r"[^\W_]+")
STOPWORDS = frozenset(
    "a an and are as at be by can do does for from how i in is it of on or that the "
    "this to was what when where which who why with you your".split()
)
 
 
def words(text: str) -> list[str]:
    return [w for w in WORD.findall(text.lower()) if len(w) <= 32]
 
 
def shard_of(term: str, shards: int) -> int:
    return zlib.crc32(term.encode("utf-8")) % shards
 
 
# ---------------------------------------------------------------- official sites
 
 
OFFICIAL_SITES = """
amazon amazon.com
google google.com
youtube youtube.com
facebook facebook.com
instagram instagram.com
whatsapp whatsapp.com
tiktok tiktok.com
x x.com
twitter x.com
reddit reddit.com
wikipedia wikipedia.org
linkedin linkedin.com
netflix netflix.com
spotify spotify.com
twitch twitch.tv
discord discord.com
telegram telegram.org
signal signal.org
snapchat snapchat.com
pinterest pinterest.com
ebay ebay.com
aliexpress aliexpress.com
etsy etsy.com
walmart walmart.com
paypal paypal.com
apple apple.com
microsoft microsoft.com
outlook outlook.com
gmail mail.google.com
yahoo yahoo.com
bing bing.com
duckduckgo duckduckgo.com
brave brave.com
firefox firefox.com
chrome google.com/chrome
proton proton.me
protonmail proton.me
tutanota tuta.com
tuta tuta.com
steam store.steampowered.com
roblox roblox.com
minecraft minecraft.net
epicgames epicgames.com
playstation playstation.com
xbox xbox.com
nintendo nintendo.com
chatgpt chatgpt.com
claude claude.ai
openai openai.com
anthropic anthropic.com
github github.com
gitlab gitlab.com
codeberg codeberg.org
stackoverflow stackoverflow.com
npm npmjs.com
pypi pypi.org
python python.org
rust rust-lang.org
docker docker.com
cloudflare cloudflare.com
linux kernel.org
archlinux archlinux.org
arch archlinux.org
debian debian.org
ubuntu ubuntu.com
fedora fedoraproject.org
mint linuxmint.com
linuxmint linuxmint.com
nixos nixos.org
gentoo gentoo.org
kali kali.org
tails tails.net
qubes qubes-os.org
tor torproject.org
mullvad mullvad.net
wireshark wireshark.org
nmap nmap.org
metasploit metasploit.com
hackthebox hackthebox.com
tryhackme tryhackme.com
shodan shodan.io
virustotal virustotal.com
owasp owasp.org
mozilla mozilla.org
sudoseek sudoseek.root.sx
root rootapp.com
"""
 
OFFICIAL = dict(line.split() for line in OFFICIAL_SITES.split("\n") if line.strip())
 
 
def official_site(query: str):
    """(name, address) if the query is asking for a well-known website, else None."""
    q = " ".join(query.lower().split())
    q = re.sub(r"^(https?://)?(www\.)?", "", q).rstrip("/")
    q = re.sub(r" (com|website|site|login|official|homepage)$", "", q)
    for name, address in OFFICIAL.items():
        if q in (name, address):
            return name, address
    q = re.sub(r"\.com$", "", q).replace(" ", "")
    if q in OFFICIAL:
        return q, OFFICIAL[q]
    if len(q) >= 6: 
        close = difflib.get_close_matches(q, OFFICIAL, n=1, cutoff=0.85)
        if close:
            return close[0], OFFICIAL[close[0]]
    return None
 
 
# ---------------------------------------------------------------- C engine
 
class WasmLib:
    """The functions of the C engine, running as WebAssembly."""
 
    def __init__(self, exports):
        self.x = exports
 
    def _write(self, data: bytes) -> int:
        from js import Uint8Array
        from pyodide.ffi import to_js
 
        ptr = self.x.wb_scratch(len(data))
        Uint8Array.new(self.x.memory.buffer, ptr, len(data)).set(to_js(data))
        return ptr
 
    def ac_reset(self):
        self.x.ac_reset()
 
    def ac_add(self, pat: bytes, weight: int) -> int:
        return self.x.ac_add(self._write(pat + b"\0"), weight)
 
    def ac_compile(self):
        self.x.ac_compile()
 
    def ac_score(self, data: bytes) -> int:
        return self.x.ac_score_buf(self._write(data), len(data)) if data else 0
 
 
def source_sha() -> str:
    lines = (C_SRC + SHIM_SRC).split("\n")
    return hashlib.sha256("\n".join(l.rstrip() for l in lines).encode()).hexdigest()
 
 
async def build_native_lib() -> WasmLib:
    from js import WebAssembly
    from pyodide.ffi import to_js
 
    if source_sha() != WASM_SOURCE_SHA256:
        raise RuntimeError("The C code changed. Run: python3 web_build.py")
    result = await WebAssembly.instantiate(to_js(base64.b64decode(WASM_B64)))
    return WasmLib(result.instance.exports)
 
 
def compile_query(lib: "WasmLib", query: str) -> None:
    lib.ac_reset()
    q = query.strip()
    if len(q) > 1:
        lib.ac_add(q.encode("utf-8"), 12)
    token = []
    for ch in q:
        if ch.isalnum() or ch in ("_", "-"):
            token.append(ch)
        else:
            if len(token) > 1:
                lib.ac_add("".join(token).encode("utf-8"), 4)
            token.clear()
    if len(token) > 1:
        lib.ac_add("".join(token).encode("utf-8"), 4)
    lib.ac_compile()
 
 
def extract_item(line_bytes: bytes, fallback_url: str) -> tuple[str, str] | None:
    try:
        obj = json.loads(line_bytes)
    except Exception:
        return None
    if not isinstance(obj, dict):
        return None
    site_url = next(
        (
            obj[k].strip()
            for k in ("url", "link", "website", "homepage", "repo_url", "html_url", "source_url")
            if isinstance(obj.get(k), str) and obj[k].strip()
        ),
        fallback_url,
    )
    desc = next(
        (
            " ".join(obj[k].split())
            for k in ("description", "summary", "abstract", "text", "content", "title", "name")
            if isinstance(obj.get(k), str) and obj[k].strip()
        ),
        "",
    )
    return site_url, desc
 
 
def extract_item(line_bytes: bytes, fallback_url: str) -> tuple[str, str] | None:
    try:
        obj = json.loads(line_bytes)
    except Exception:
        return None
    if not isinstance(obj, dict):
        return None
    site_url = next(
        (
            obj[k].strip()
            for k in ("url", "link", "website", "homepage", "repo_url", "html_url", "source_url")
            if isinstance(obj.get(k), str) and obj[k].strip()
        ),
        fallback_url,
    )
    desc = next(
        (
            " ".join(obj[k].split())
            for k in ("description", "summary", "abstract", "text", "content", "title", "name")
            if isinstance(obj.get(k), str) and obj[k].strip()
        ),
        "",
    )
    return site_url, desc
 
 
# ---------------------------------------------------------------- download index once only tho
 
_lib = None
_meta = None
_cache = None
_files: dict = {}  
_downloaded = 0
 
 
async def _open_cache(name):
    from js import caches
 
    try:
        return await caches.open(name)
    except Exception:
        return None 
 
 
async def _load_meta():
    """meta.json is tiny and says which build of the index is current."""
    from js import Response, caches, fetch
 
    store = await _open_cache("sudoseek-meta")
    text = None
    try:
        # A new address every time, so GitHub's own cache can never hand back an old copy.
        resp = await fetch(f"{DATA}meta.json?t={int(time.time())}", cache="no-store")
        if resp.ok:
            text = await resp.text()
            if store:
                await store.put(DATA + "meta.json", Response.new(text))
    except Exception:
        pass
    if text is None and store:
        saved = await store.match(DATA + "meta.json")
        if saved:
            text = await saved.text()
    if text is None:
        raise RuntimeError("Search index not found. Check the Actions tab of the repository.")
    meta = json.loads(text)
    try:  
        for name in (await caches.keys()).to_py():
            if name.startswith("sudoseek-") and name not in ("sudoseek-meta", "sudoseek-" + meta["build"]):
                await caches.delete(name)
    except Exception:
        pass
    return meta
 
 
async def _download(path: str) -> bytes:
    """Return one index file, from the browser's saved copy when there is one."""
    global _downloaded
    from js import Uint8Array, fetch
 
    url = f"{DATA}{path}?v={_meta['build']}"
    if _cache:
        saved = await _cache.match(url)
        if saved:
            return Uint8Array.new(await saved.arrayBuffer()).to_bytes()
    resp = await fetch(url)
    if not resp.ok:
        raise RuntimeError(f"{path}: HTTP {resp.status}")
    copy = resp.clone()
    data = Uint8Array.new(await resp.arrayBuffer()).to_bytes()
    _downloaded += len(data)
    if _cache:
        try:
            await _cache.put(url, copy)
        except Exception:
            pass  # storage full if it gets full lol
    return data
 
 
async def _load(path: str, decode):
    if path not in _files:
        _files[path] = decode(gzip.decompress(await _download(path)))
    return _files[path]
 
 
def _decode_terms(blob: bytes):
    head = 4 + int.from_bytes(blob[:4], "little")
    return json.loads(blob[4:head]), blob[head:]
 
 
async def _postings(term: str):
    """(document ids, weights) for one word."""
    table, body = await _load(f"terms/{shard_of(term, _meta['shards']):04d}.gz", _decode_terms)
    if term not in table:
        return [], []
    offset, count = table[term]
    packed = array("I", body[offset * 4 : (offset + count) * 4]) 
    return list(accumulate(v >> 8 for v in packed)), [v & 255 for v in packed]
 
 
# ---------------------------------------------------------------- search
 
async def search(query: str, lib, top_k: int = TOP_K) -> list[dict]:
    all_terms = list(dict.fromkeys(words(query)))[:12]
    terms = [t for t in all_terms if t not in STOPWORDS] or all_terms
    if not terms:
        return []
    site = official_site(query)
 
    total = _meta["docs"]
    score: dict[int, float] = {}
    matched: dict[int, int] = {}
    for ids, weights in await asyncio.gather(*map(_postings, terms)):
        if not ids:
            continue
        idf = math.log(1 + (total - len(ids) + 0.5) / (len(ids) + 0.5))
        for doc, w in zip(ids, weights):
            score[doc] = score.get(doc, 0.0) + idf * w
            matched[doc] = matched.get(doc, 0) + 1
 
   
    best = heapq.nlargest(CANDIDATES, score, key=lambda d: (matched[d], score[d]))
    size = _meta["chunk"]
    paths = list(dict.fromkeys(f"docs/{d // size:05d}.gz" for d in best))
    chunks = dict(zip(paths, await asyncio.gather(*(_load(p, json.loads) for p in paths))))
 
    compile_query(lib, query)  
    ranked = []
    for d in best:
        chunk = chunks[f"docs/{d // size:05d}.gz"]
        url, title, desc, host, icon = chunk[d % size]
        phrase = lib.ac_score(f"{title}\n{url}\n{desc}".encode("utf-8"))
        item = {"url": url, "title": title or host, "desc": desc, "host": host, "icon": icon}
        ranked.append((matched[d], score[d] * (1 + min(phrase, 200) / 200), item))
    ranked.sort(key=lambda r: r[:2], reverse=True)
 
    results, seen = [], set()
    if site:
        name, address = site
        host = address.split("/")[0]
        results.append({"url": f"https://{address}", "title": f"{name.title()} (official site)",
                        "desc": f"Go to {address}", "host": host,
                        "icon": _meta.get("official_icons", {}).get(address, "")})
        seen.add(address)
    for _, _, item in ranked:
        key = re.sub(r"^https?://(www\.)?", "", item["url"]).rstrip("/")
        if key not in seen:
            seen.add(key)
            results.append(item)
    results = results[:top_k]
 
    async def logo(item):  #
        if item["icon"]:
            try:
                item["icon"] = await _load(f"icons/{item['icon']}.gz", bytes.decode)
            except Exception:
                item["icon"] = ""
 
    await asyncio.gather(*map(logo, results))
    return results
 
 
async def init():
    global _lib, _meta, _cache
    _lib = await build_native_lib()
    _meta = await _load_meta()
    _cache = await _open_cache("sudoseek-" + _meta["build"])
    print(BANNER)  
 
 
_busy = None
 
 
async def web_search(query: str) -> str:
    """Called by index.html."""
    global _busy, _downloaded
    _busy = _busy or asyncio.Lock()
    async with _busy:  
        start, _downloaded = time.time(), 0
        results = await search(query, _lib)
        return json.dumps({"results": results, "seconds": time.time() - start, "bytes": _downloaded})
 
 
def rebuild_wasm():
    """Developer tool, not used by the website: recompile the C into this file."""
    with tempfile.TemporaryDirectory() as tmp:
        files = {"engine.c": C_SRC, "shim.c": SHIM_SRC, **SHIM_HEADERS}
        for name, text in files.items():
            with open(os.path.join(tmp, name), "w", encoding="utf-8") as f:
                f.write(text)
        exports = ["ac_reset", "ac_add", "ac_compile", "ac_score_buf", "ac_find_hit_lines", "wb_scratch"]
        subprocess.run(
            ["clang", "--target=wasm32", "-O3", "-nostdlib", "-fno-builtin", "-mbulk-memory", "-I.",
             "-Wl,--no-entry", *[f"-Wl,--export={n}" for n in exports],
             "engine.c", "shim.c", "-o", "engine.wasm"],
            cwd=tmp, check=True,
        )
        with open(os.path.join(tmp, "engine.wasm"), "rb") as f:
            b64 = base64.b64encode(f.read()).decode()
    with open(__file__, encoding="utf-8") as f:
        text = f.read()
    head = text[: text.rindex("\n# --- compiled engine ---")]
    sha = source_sha()
    lines = "\n".join(f'    "{b64[i:i + 96]}"' for i in range(0, len(b64), 96))
    tail = f'\n# --- compiled engine ---\nWASM_SOURCE_SHA256 = "{sha}"\nWASM_B64 = (\n{lines}\n)\n\n{MAIN}'
    with open(__file__, "w", encoding="utf-8") as f:
        f.write(head + tail)
    print("Rebuilt WebAssembly engine.")
 
 
MAIN = 'if __name__ == "__main__" and sys.platform != "emscripten":\n    rebuild_wasm()\n'
 
# --- compiled engine ---
WASM_SOURCE_SHA256 = "15a4ba0a0ae4dc267a6c1637f22d9286ac1e005f2a8a159b273b14309c408341"
WASM_B64 = (
    "AGFzbQEAAAABJAZgAABgAn9/AX9gBn9/f39/fwF/YAF/AX9gAX8AYAN/f38BfwMNDAABAAECAwQFAQUDAwUDAQACBggBfwFB"
    "kIgECwdbBwZtZW1vcnkCAAhhY19yZXNldAAABmFjX2FkZAABCmFjX2NvbXBpbGUAAgxhY19zY29yZV9idWYAAxFhY19maW5k"
    "X2hpdF9saW5lcwAECndiX3NjcmF0Y2gACwrpEQxMAQF/AkBBACgCgIiAgAAiAA0AQQBBAUGY0sAAEIiAgIAAIgA2AoCIgIAA"
    "CyAAQQBBmNLAABCHgICAABpBACgCgIiAgABBATYCkNJAC4kCAQR/QQAhAgJAIABFDQBBACgCgIiAgAAiA0UNACAALQAARQ0A"
    "IAMoApTSQCIEQT9KDQBBASECIAMgBEEBajYClNJAIAMgBEECdGpBkNDAAGogATYCAAJAAkAgAC0AACIBDQBBACEADAELIABB"
    "AWohBUEAIQADQCABQf8BcRCKgICAACEBAkBBACgCgIiAgAAiAyAAQQp0aiABQf8BcUECdGoiASgCACIADQACQCADKAKQ0kAi"
    "AEGBCEwNAEEADwsgAyAAQQFqNgKQ0kAgASAANgIACyAFLQAAIQEgBUEBaiEFIAENAAsLIAMgAEECdGpBiLDAAGoiACAAKAIA"
    "QQEgBHRyNgIACyACC5wDAQt/AkBBACgCgIiAgAAiAEUNACAAKAKQ0kBBAnRBCGoQhYCAgAAhAUEAKAKAiICAACECQQAhAEEA"
    "IQMDQAJAIAIgAGoiBCgCACIFRQ0AIAIgBUECdGpBgJDAAGpBADYCACABIANBAnRqIAU2AgAgA0EBaiEDCwJAIARBBGooAgAi"
    "BUUNACACIAVBAnRqQYCQwABqQQA2AgAgASADQQJ0aiAFNgIAIANBAWohAwsgAEEIaiIAQYAIRw0ACwJAIANBAUgNAEEAIQYg"
    "AkGIsMAAaiEHA0AgByABIAZBAnRqKAIAIgBBAnQiBWoiBCAEKAIAIAcgAiAFakGAkMAAaigCACIFQQJ0aigCAHI2AgAgAiAA"
    "QQp0aiEIIAIgBUEKdGohCUEAIQADQCAJIABqKAIAIQQCQAJAIAggAGoiCigCACIFRQ0AIAIgBUECdGpBgJDAAGogBDYCACAB"
    "IANBAnRqIAU2AgAgA0EBaiEDDAELIAogBDYCAAsgAEEEaiIAQYAIRw0ACyAGQQFqIgYgA0gNAAsLIAEQhoCAgAALC8kBAQh/"
    "QQAhAgJAIAFFDQAgAEUNAEEAKAKAiICAAEUNAEEAIQNBACEEQQAhBUEAIQYDQCAAIAVqLQAAEIqAgIAAIQICQEEAKAKAiICA"
    "ACIHIAcgA0EKdGogAkH/AXFBAnRqKAIAIgNBAnRqQYiwwABqKAIAIghFDQAgCCECA0AgByACaEECdGpBkNDAAGooAgAgBmoh"
    "BiACQX9qIAJxIgkhAiAJDQALIAggBHIhBAsgBUEBaiIFIAFHDQALIARpQRRsIAZqIQILIAIL3gQBDX9BACEGAkAgBUEBSA0A"
    "IAFFDQAgAEUNAEEAKAKAiICAAEUNAEEAIQdBACEIQQAhCUEAIQoDQCAAIAlqLQAAEIqAgIAAIQsCQEEAKAKAiICAACIMIAwg"
    "B0EKdGogC0H/AXFBAnRqKAIAIgdBAnRqQYiwwABqKAIAIg1FDQAgDSELA0AgDCALaEECdGpBkNDAAGooAgAgCmohCiALQX9q"
    "IAtxIg4hCyAODQALIA0gCHIhCAsgCUEBaiIJIAFHDQALQQAhBiAIaUEUbEEAIAprRg0AIAFBAUgNACAFQQFIDQAgACABaiEP"
    "QQAhBiAAIQ0DQAJAIA1BCiAPIA1rEImAgIAAIhAgDyAQGyIHIA1NDQADQCAHQX9qIgstAABBd2oiCkEXSw0BQQEgCnRBkYCA"
    "BHFFDQEgCyEHIAsgDUsNAAsgDSEHCwJAIAcgDUYNACANRQ0AQQAoAoCIgIAARQ0AIAcgDWshEUEAIQFBACESQQAhCUEAIQoD"
    "QCANIAlqLQAAEIqAgIAAIQsCQEEAKAKAiICAACIMIAwgAUEKdGogC0H/AXFBAnRqKAIAIgFBAnRqQYiwwABqKAIAIghFDQAg"
    "CCELA0AgDCALaEECdGpBkNDAAGooAgAgCmohCiALQX9qIAtxIg4hCyAODQALIAggEnIhEgsgCUEBaiIJIBFHDQALIBJpQRRs"
    "IApqIgpFDQAgAiAGQQJ0IgtqIA0gAGs2AgAgAyALaiAHIABrNgIAIAQgC2ogCjYCACAGQQFqIQYLIBBBAWogDyAQGyINIA9P"
    "DQEgBiAFSA0ACwsgBgt1AQJ/QQBBACgChIiAgAAiAUGQiISAAEEPakFwcSABGyIBNgKIiICAAEEAIAEgAEEPakFwcWoiADYC"
    "hIiAgAACQAJAPwBBEHQiAiAATw0AIAAgAmtB//8DakEQdkAAQX9GDQFBACgCiIiAgAAhAQsgAQ8LAAALHgACQEEAKAKIiICA"
    "ACAARw0AQQAgADYChIiAgAALC5oBAQN/AkAgAkUNACAAIQMgAiEEAkAgAkEHcSIFRQ0AIAJBeHEhBCAAIQMDQCADIAE6AAAg"
    "A0EBaiEDIAVBf2oiBQ0ACwsgAkEISQ0AA0AgAyABOgAHIAMgAToABiADIAE6AAUgAyABOgAEIAMgAToAAyADIAE6AAIgAyAB"
    "OgABIAMgAToAACADQQhqIQMgBEF4aiIEDQALCyAAC+EBAQN/QQBBACgChIiAgAAiAkGQiISAAEEPakFwcSACGyIDNgKIiICA"
    "AEEAIAMgASAAbCIEQQ9qQXBxaiIANgKEiICAAAJAAkA/AEEQdCIBIABPDQAgACABa0H//wNqQRB2QABBf0YNAUEAKAKIiICA"
    "ACEDCwJAIARFDQACQAJAIARBB3EiAQ0AIAMhACAEIQIMAQsgBEF4cSECIAMhAANAIABBADoAACAAQQFqIQAgAUF/aiIBDQAL"
    "CyAEQQhJDQADQCAAQgA3AAAgAEEIaiEAIAJBeGoiAg0ACwsgAw8LAAALNwACQCACRQ0AIAFB/wFxIQEDQAJAIAAtAAAgAUcN"
    "ACAADwsgAEEBaiEAIAJBf2oiAg0ACwtBAAsTACAAQSBqIAAgAEG/f2pBGkkbC2YBAn8CQEEAKAKEiICAACIBDQBBAEGQiISA"
    "AEEPakFwcSIBNgKEiICAAAsCQAJAPwBBEHQiAiABIABqIgBPDQAgACACa0H//wNqQRB2QABBf0YNAUEAKAKEiICAACEBCyAB"
    "DwsAAAsApAEEbmFtZQAMC2VuZ2luZS53YXNtAXsMAAhhY19yZXNldAEGYWNfYWRkAgphY19jb21waWxlAwxhY19zY29yZV9i"
    "dWYEEWFjX2ZpbmRfaGl0X2xpbmVzBQZtYWxsb2MGBGZyZWUHBm1lbXNldAgGY2FsbG9jCQZtZW1jaHIKB3RvbG93ZXILCndi"
    "X3NjcmF0Y2gHEgEAD19fc3RhY2tfcG9pbnRlcgA4CXByb2R1Y2VycwEMcHJvY2Vzc2VkLWJ5AQxVYnVudHUgY2xhbmcRMTgu"
    "MS4zICgxdWJ1bnR1MSkAOQ90YXJnZXRfZmVhdHVyZXMDKwtidWxrLW1lbW9yeSsPbXV0YWJsZS1nbG9iYWxzKwhzaWduLWV4"
    "dA=="
)
 
if __name__ == "__main__" and sys.platform != "emscripten":
    rebuild_wasm()
 
