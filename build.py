# SudoSeek Engine 
# 2026 
# Version: v0.2 Beta

      ############################      
   ##################################   
  ####################################  
 ###################################### 
########################################
########################################
########################################
########################################
#########################      #########
#####  ################  ######  #######
#######  #############  #  #####  ######
#########  ###########  ########  ######
###########  #########  ########  ######
#########  ############  ######  #######
#######  ################       ########
#####  ########      ###########  ######
 ################################  #### 
  ################################  ##  
   ##################################   
      ############################

 ####             ##         ####                ##
##  ##            ##        ##  ##               ##
##     ##  ##  #####  ####  ##      ####   ####  ##  ##
 ####  ##  ## ##  ## ##  ##  ####  ##  ## ##  ## ## ##
    ## ##  ## ##  ## ##  ##     ## ###### ###### ####
##  ## ##  ## ##  ## ##  ## ##  ## ##     ##     ## ##
 ####   ####   #####  ####   ####   ####   ####  ##  ##
# ~/.local/share/SudoSeek/venv/bin/python ~/Desktop/wasp_client/build.py





from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes
import json
import os
import subprocess
import sys
import tempfile
import urllib.request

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


def build_native_lib() -> ctypes.CDLL:
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    c_path = os.path.join(tempfile.gettempdir(), "ac_jsonl_engine.c")
    so_path = os.path.join(tempfile.gettempdir(), f"ac_jsonl_engine{ext}")
    with open(c_path, "w", encoding="utf-8") as f:
        f.write(C_SRC)
    subprocess.run(
        ["cc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path],
        check=True,
    )
    lib = ctypes.CDLL(so_path)
    lib.ac_reset.argtypes = []
    lib.ac_reset.restype = None
    lib.ac_add.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
    lib.ac_add.restype = ctypes.c_int
    lib.ac_compile.argtypes = []
    lib.ac_compile.restype = None
    lib.ac_score_buf.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
    lib.ac_score_buf.restype = ctypes.c_uint32
    lib.ac_find_hit_lines.argtypes = [
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_int,
    ]
    lib.ac_find_hit_lines.restype = ctypes.c_int
    return lib


def compile_query(lib: ctypes.CDLL, query: str) -> None:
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


def fetch_and_scan(url: str, lib: ctypes.CDLL, max_hits: int = 256) -> list[tuple[int, str, str]]:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0",
            "Accept-Encoding": "identity",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=8) as resp:
            raw = resp.read()
    except Exception:
        return []
    if not raw:
        return []

    starts = (ctypes.c_int32 * max_hits)()
    ends = (ctypes.c_int32 * max_hits)()
    scores = (ctypes.c_uint32 * max_hits)()

    n = lib.ac_find_hit_lines(raw, len(raw), starts, ends, scores, max_hits)
    out: list[tuple[int, str, str]] = []
    for i in range(n):
        s = int(starts[i])
        e = int(ends[i])
        sc = int(scores[i])
        parsed = extract_item(raw[s:e], url)
        if parsed:
            site_url, desc = parsed
            out.append((sc, site_url, desc))
    return out


def search(urls: list[str], query: str, top_k: int = 15, timeout_sec: float = 10.0) -> None:
    lib = build_native_lib()
    compile_query(lib, query)
    hits: list[tuple[int, str, str]] = []
    workers = max(1, len(urls))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(fetch_and_scan, u, lib) for u in urls]
        try:
            for fut in as_completed(futs, timeout=timeout_sec):
                try:
                    hits.extend(fut.result(timeout=1))
                except Exception:
                    pass
        except TimeoutError:
            pass

    hits.sort(key=lambda x: x[0], reverse=True)
    for _, site_url, desc in hits[:top_k]:
        print(f"{site_url} — {desc}")








def main():
    print(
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

    search_query = input(" Search > ")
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
    results =  search(URLS, query=search_query, top_k=15, timeout_sec=10.0)
    print(results)
if __name__ == "__main__":
    main()
