# SudoSeek Engine
# 2026
# Version: v0.2 Beta (web build)
#
# Browser version of build.py. It runs inside Pyodide (loaded by index.html),
# so it is pure Python: no C compiler, no ctypes, no threads, no input().
# The C Aho-Corasick scorer is replaced by str.find() scanning, which runs at
# C speed inside Python and gives the same scores as build.py.
 
import asyncio
import json
 
MAX_PATS = 64
MAX_HITS = 256
 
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
 
 
def build_patterns(query: str) -> list[tuple[str, int]]:
    pats: list[tuple[str, int]] = []
    q = query.strip()
    if len(q) > 1:
        pats.append((q.lower(), 12))
    token = []
    for ch in q:
        if ch.isalnum() or ch in ("_", "-"):
            token.append(ch)
        else:
            if len(token) > 1:
                pats.append(("".join(token).lower(), 4))
            token.clear()
    if len(token) > 1:
        pats.append(("".join(token).lower(), 4))
    return pats[:MAX_PATS]
 
 
def count_overlap(text: str, pat: str) -> int:
    n = 0
    i = text.find(pat)
    while i != -1:
        n += 1
        i = text.find(pat, i + 1)
    return n
 
 
def score_line(low: str, pats: list[tuple[str, int]]) -> int:
    total = 0
    seen = 0
    for pat, weight in pats:
        c = count_overlap(low, pat)
        if c:
            total += weight * c
            seen += 1
    return total + seen * 20 if total else 0
 
 
def find_hit_lines(raw: str, pats: list[tuple[str, int]]) -> list[tuple[int, str]]:
    low = raw.lower()
    hits: list[tuple[int, str]] = []
 
    if len(low) == len(raw):
        starts: set[int] = set()
        for pat, _ in pats:
            i = low.find(pat)
            while i != -1:
                starts.add(low.rfind("\n", 0, i) + 1)
                nl = low.find("\n", i)
                if nl == -1:
                    break
                i = low.find(pat, nl + 1)
        for ls in sorted(starts):
            if len(hits) >= MAX_HITS:
                break
            le = low.find("\n", ls)
            if le == -1:
                le = len(low)
            sc = score_line(low[ls:le].rstrip("\r \t"), pats)
            if sc > 0:
                hits.append((sc, raw[ls:le].rstrip("\r \t")))
    else:
        for line_raw, line_low in zip(raw.split("\n"), low.split("\n")):
            if len(hits) >= MAX_HITS:
                break
            sc = score_line(line_low.rstrip("\r \t"), pats)
            if sc > 0:
                hits.append((sc, line_raw.rstrip("\r \t")))
    return hits
 
 
def extract_item(line: str, fallback_url: str) -> tuple[str, str] | None:
    try:
        obj = json.loads(line)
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
 
 
async def _get(url: str) -> str:
    from pyodide.http import pyfetch
 
    resp = await pyfetch(url)
    if not resp.ok:
        return ""
    return await resp.string()
 
 
async def fetch_and_scan(url: str, pats: list[tuple[str, int]]) -> list[tuple[int, str, str]]:
    try:
        raw = await asyncio.wait_for(_get(url), timeout=8)
    except Exception:
        return []
    if not raw:
        return []
 
    out: list[tuple[int, str, str]] = []
    for sc, line in find_hit_lines(raw, pats):
        parsed = extract_item(line, url)
        if parsed:
            site_url, desc = parsed
            out.append((sc, site_url, desc))
    return out
 
 
async def search(urls: list[str], query: str, top_k: int = 15, timeout_sec: float = 10.0) -> list[tuple[str, str]]:
    pats = build_patterns(query)
    if not pats:
        return []
    tasks = [asyncio.ensure_future(fetch_and_scan(u, pats)) for u in urls]
    done, pending = await asyncio.wait(tasks, timeout=timeout_sec)
    for t in pending:
        t.cancel()
 
    hits: list[tuple[int, str, str]] = []
    for t in done:
        try:
            hits.extend(t.result())
        except Exception:
            pass
 
    hits.sort(key=lambda x: x[0], reverse=True)
    return [(site_url, desc) for _, site_url, desc in hits[:top_k]]
 
 
async def search_web(query: str) -> str:
    # Called from index.html. Returns JSON so the page only needs JSON.parse.
    results = await search(URLS, query, top_k=15, timeout_sec=10.0)
    return json.dumps([{"url": u, "desc": d} for u, d in results])
 
