# SudoSeek Engine
# 2026
# Version: v0.2 Beta (web build)
#
# build.py running inside the browser (Pyodide). index.html loads this file from
# raw.githubusercontent.com. Visitors install nothing.
#
# The C engine below is unchanged. A browser has no C compiler, so it is compiled
# ahead of time to WebAssembly (WASM_B64 at the bottom of this file).
# Only if you EDIT the C code, rebuild once with clang + lld:
#     python3 web_build.py
 
import asyncio
import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
 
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
 
MAX_HITS = 256
IN_FLIGHT = 3  # index parts each worker downloads at once (limits memory use)
 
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
 
URLS: list[str] = [
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-000.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-001.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-002.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-003.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-004.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-005.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-006.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-007.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-008.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-009.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-010.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-011.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-012.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-013.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-014.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-015.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-016.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-017.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-018.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-019.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-020.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-021.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-022.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-023.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-024.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-025.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-026.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-027.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-028.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-029.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-030.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-031.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-032.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-033.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-034.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-035.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-036.jsonl",
    "https://raw.githubusercontent.com/PepperLinux/SudoSeek/refs/heads/main/Index/part-037.jsonl",
]
 
 
class WasmLib:
    """Same functions build.py gets from ctypes, backed by WebAssembly."""
 
    def __init__(self, exports):
        self.x = exports
 
    def _view(self, kind, ptr, length):
        # Always re-read memory.buffer: it is replaced whenever memory grows.
        return kind.new(self.x.memory.buffer, ptr, length)
 
    def ac_reset(self):
        self.x.ac_reset()
 
    def ac_add(self, pat: bytes, weight: int) -> int:
        from js import Uint8Array
        from pyodide.ffi import to_js
 
        data = pat + b"\0"
        ptr = self.x.wb_scratch(len(data))
        self._view(Uint8Array, ptr, len(data)).set(to_js(data))
        return self.x.ac_add(ptr, weight)
 
    def ac_compile(self):
        self.x.ac_compile()
 
    def ac_find_hit_lines(self, js_bytes, max_hits: int):
        """Scan a JavaScript Uint8Array. Returns [(score, start, end)] and the buffer address."""
        from js import Int32Array, Uint32Array, Uint8Array
 
        length = js_bytes.length
        buf_at = (length + 3) & ~3
        base = self.x.wb_scratch(buf_at + max_hits * 12)
        self._view(Uint8Array, base, length).set(js_bytes)
        starts_p = base + buf_at
        ends_p = starts_p + max_hits * 4
        scores_p = ends_p + max_hits * 4
        n = self.x.ac_find_hit_lines(base, length, starts_p, ends_p, scores_p, max_hits)
        starts = self._view(Int32Array, starts_p, n).to_py().tolist()
        ends = self._view(Int32Array, ends_p, n).to_py().tolist()
        scores = self._view(Uint32Array, scores_p, n).to_py().tolist()
        return list(zip(scores, starts, ends)), base
 
    def line(self, base: int, start: int, end: int) -> bytes:
        from js import Uint8Array
 
        return self._view(Uint8Array, base + start, end - start).to_bytes()
 
 
async def build_native_lib() -> WasmLib:
    from js import WebAssembly
    from pyodide.ffi import to_js
 
    if hashlib.sha256((C_SRC + SHIM_SRC).encode()).hexdigest() != WASM_SOURCE_SHA256:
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
 
 
async def fetch_and_scan(url, lib, signal, best, top_k=15, max_hits=MAX_HITS):
    """Download one index part and scan it. Returns None if the download failed."""
    from js import Uint8Array, fetch
 
    try:
        # No custom headers: the browser handles gzip and caching itself.
        resp = await fetch(url, signal=signal)
        if not resp.ok:
            return None
        raw = Uint8Array.new(await resp.arrayBuffer())
    except Exception:
        return None
    if signal.aborted or not raw.length:
        return []
 
    # No "await" from here on, so nothing else can touch the engine's memory.
    hits, base = lib.ac_find_hit_lines(raw, max_hits)
    hits.sort(key=lambda h: h[0], reverse=True)
    # Only decode JSON for lines that can still reach the top results.
    floor = best[top_k - 1][0] if len(best) >= top_k else 0
    out: list[tuple[int, str, str]] = []
    for sc, s, e in hits:
        if sc <= floor or len(out) >= top_k:
            break
        parsed = extract_item(lib.line(base, s, e), url)
        if parsed:
            site_url, desc = parsed
            out.append((sc, site_url, desc[:300]))
    return out
 
 
async def search(urls, query, lib, ctrl, top_k=15, timeout_sec=300.0, on_progress=None):
    compile_query(lib, query)
    best: list[tuple[int, str, str]] = []
    done = failed = 0
    gate = asyncio.Semaphore(IN_FLIGHT)
 
    async def one(url):
        async with gate:
            if ctrl.signal.aborted:
                return None
            return await fetch_and_scan(url, lib, ctrl.signal, best, top_k)
 
    def report():
        if on_progress:
            on_progress(done, len(urls), failed, best)
 
    tasks = [asyncio.ensure_future(one(u)) for u in urls]
    try:
        for fut in asyncio.as_completed(tasks, timeout=timeout_sec):
            hits = await fut
            done += 1
            if hits is None:
                failed += 1
            else:
                best.extend(hits)
                best.sort(key=lambda x: x[0], reverse=True)
                del best[top_k:]
            report()
    except TimeoutError:
        ctrl.abort()
        failed += len(urls) - done
        done = len(urls)
        report()
    return best
 
 
_lib = None
_ctrl = None
 
 
async def init():
    global _lib
    _lib = await build_native_lib()
    print(BANNER)  # shows up in the browser console
 
 
async def web_search(query, shard, shards, send):
    """Called by index.html. Each background worker searches its own slice of URLS."""
    global _ctrl
    from js import AbortController
 
    if _ctrl:
        _ctrl.abort()  # a newer search replaces the old one
    ctrl = _ctrl = AbortController.new()
 
    def progress(done, total, failed, best):
        if ctrl is _ctrl:
            send(json.dumps({
                "done": done,
                "total": total,
                "failed": failed,
                "hits": [{"score": s, "url": u, "desc": d} for s, u, d in best],
            }))
 
    await search(URLS[shard::shards], query, _lib, ctrl, on_progress=progress)
 
 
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
    sha = hashlib.sha256((C_SRC + SHIM_SRC).encode()).hexdigest()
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
 
