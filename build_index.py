#!/usr/bin/env python3


 
import base64
import glob
import gzip
import hashlib
import html.parser
import json
import os
import sys
import urllib.parse
import urllib.request
from array import array
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
 
from web_build import OFFICIAL, extract_item, shard_of, words
 
SHARDS = 2048
CHUNK = 64
MAX_ICON = 40_000
 
 
# ---------------------------------------------------------------- for website logos only for this part
 
class IconLinks(html.parser.HTMLParser):
    def __init__(self):
        super().__init__()
        self.found = []
 
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "link" and "icon" in (a.get("rel") or "").lower() and a.get("href"):
            self.found.append(a["href"])
 
 
def image_type(data: bytes):
    if data.startswith(b"\x89PNG"):
        return "image/png"
    if data.startswith(b"\x00\x00\x01\x00"):
        return "image/x-icon"
    if data.startswith(b"GIF8"):
        return "image/gif"
    if data.startswith(b"\xff\xd8\xff"):
        return "image/jpeg"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    head = data[:300].lstrip().lower()
    if head.startswith(b"<svg") or (head.startswith(b"<?xml") and b"<svg" in data[:2000].lower()):
        return "image/svg+xml"
    return None
 
 
def get(url: str, limit: int):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (SudoSeek icon fetcher)"})
    with urllib.request.urlopen(req, timeout=6) as resp:
        return resp.read(limit + 1), resp.geturl()
 
 
def as_data_uri(url: str) -> str:
    try:
        if url.startswith("data:image/"):
            return url if len(url) <= MAX_ICON * 4 // 3 else ""
        if not url.startswith(("http://", "https://")):
            return ""
        data, _ = get(url, MAX_ICON)
        kind = image_type(data)
        if kind and len(data) <= MAX_ICON:
            return f"data:{kind};base64,{base64.b64encode(data).decode()}"
    except Exception:
        pass
    return ""
 
 
def fetch_icon(origin: str) -> str:
    try:
        page, final = get(origin + "/", 200_000)
        parser = IconLinks()
        parser.feed(page.decode("utf-8", "replace"))
        candidates = [urllib.parse.urljoin(final, h) for h in parser.found[:4]]
    except Exception:
        candidates = []
    for url in candidates + [origin + "/favicon.ico"]:
        icon = as_data_uri(url)
        if icon:
            return icon
    return ""
 
 

 
def records(folder: str):
    for path in sorted(glob.glob(os.path.join(folder, "*.jsonl"))):
        with open(path, "rb") as f:
            for line in f:
                parsed = extract_item(line, "")
                if parsed and parsed[0].startswith(("http://", "https://")):
                    yield parsed[0], json.loads(line)
 
 
def snippet(obj: dict) -> str:
    desc = " ".join(str(obj.get("description") or "").split())
    if len(desc) < 40:  
        lines = [l.strip() for l in str(obj.get("text") or "").split("\n")]
        body = " ".join(l for l in lines if len(l) >= 60)[:600]
        desc = " ".join((body or desc or " ".join(lines)[:600]).split())
    return desc[:240]
 
 
def write_gz(path: str, data: bytes):
    with open(path, "wb") as f:
        f.write(gzip.compress(data, 9, mtime=0))
 
 
def main(src: str, out: str, icons_wanted: bool = True):
    os.makedirs(os.path.join(out, "terms"), exist_ok=True)
    os.makedirs(os.path.join(out, "docs"), exist_ok=True)
    os.makedirs(os.path.join(out, "icons"), exist_ok=True)
 
    seen, lengths, origins = set(), 0, {}
    for url, obj in records(src):
        if url not in seen:
            seen.add(url)
            lengths += len(str(obj.get("text") or ""))
            parts = urllib.parse.urlsplit(url)
            origins.setdefault(parts.netloc, f"{parts.scheme}://{parts.netloc}")
    average = max(1.0, lengths / max(1, len(seen)))
    print(f"{len(seen)} pages from {len(origins)} sites", flush=True)
 
    icons, official = {}, {}
    if icons_wanted:
        with ThreadPoolExecutor(32) as pool:
            addresses = sorted(set(OFFICIAL.values()))
            found = pool.map(fetch_icon, ["https://" + a.split("/")[0] for a in addresses])
            official = {a: i for a, i in zip(addresses, found) if i}
            icons = {h: i for h, i in zip(origins, pool.map(fetch_icon, origins.values())) if i}
        print(f"Got logos for {len(icons)} sites", flush=True)
 
    icon_files = {}  
    for host, uri in icons.items():
        icon_files[host] = hashlib.sha256(uri.encode()).hexdigest()[:16]
        write_gz(os.path.join(out, "icons", icon_files[host] + ".gz"), uri.encode())
 
    official_files = {}
    for address, uri in official.items():
        official_files[address] = hashlib.sha256(uri.encode()).hexdigest()[:16]
        write_gz(os.path.join(out, "icons", official_files[address] + ".gz"), uri.encode())
 
    postings: dict[str, array] = {}  
    digest = hashlib.sha256()
    docs, count = [], 0
 
    def flush():
        data = json.dumps(docs, ensure_ascii=False, separators=(",", ":")).encode("utf-8", "replace")
        digest.update(data)
        write_gz(os.path.join(out, "docs", f"{(count - 1) // CHUNK:05d}.gz"), data)
        docs.clear()
 
    done = set()
    for url, obj in records(src):
        if url in done:
            continue
        done.add(url)
        title = " ".join(str(obj.get("title") or "").split())[:160]
        text = str(obj.get("text") or "")
        in_title = set(words(title))
        in_url = set(words(url)) - {"http", "https", "www"}
        tf = Counter(words(text))
        tf.update(words(str(obj.get("description") or "")))
        norm = 1.2 * (0.25 + 0.75 * len(text) / average)
        for term in tf.keys() | in_title | in_url:
            n = tf.get(term, 0)
            weight = 100 * n / (n + norm) + (100 if term in in_title else 0) + (50 if term in in_url else 0)
            entry = postings.get(term)
            if entry is None:
                entry = postings[term] = array("I", [0])
            entry.append((count - entry[0]) << 8 | max(1, min(255, round(weight))))
            entry[0] = count
        host = urllib.parse.urlsplit(url).netloc
        docs.append([url, title, snippet(obj), host, icon_files.get(host, "")])
        count += 1
        if len(docs) == CHUNK:
            flush()
    if docs:
        flush()
 
    shards = [[] for _ in range(SHARDS)]
    for term in postings:
        shards[shard_of(term, SHARDS)].append(term)
    for number, terms in enumerate(shards):
        table, body, offset = {}, [], 0
        for term in sorted(terms):
            values = postings[term][1:]
            table[term] = [offset, len(values)]
            offset += len(values)
            body.append(values.tobytes())
        head = json.dumps(table, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        data = len(head).to_bytes(4, "little") + head + b"".join(body)
        digest.update(data)
        write_gz(os.path.join(out, "terms", f"{number:04d}.gz"), data)
 
    digest.update(json.dumps([OFFICIAL, official_files], sort_keys=True).encode())
    with open(os.path.join(out, "meta.json"), "w") as f:
        json.dump({"build": digest.hexdigest()[:12], "docs": count, "shards": SHARDS, "chunk": CHUNK,
                   "official_icons": official_files}, f)
    print(f"Indexed {count} pages, {len(postings)} words", flush=True)
 
 
if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], "--no-icons" not in sys.argv)
 
 
