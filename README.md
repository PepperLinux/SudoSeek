<div align="center">

<img src="https://github.com/PepperLinux/SudoSeek/blob/main/logo.png?raw=true" alt="SudoSeek logo" width="150">

# SudoSeek

**A highly secure search engine for hackers, OSINT researchers, Linux users and coders.**

<br>

<!-- ============ STATUS BAR ============ -->
<img src="https://img.shields.io/badge/STATUS-CURRENTLY%20BUILDING-FFB000?style=for-the-badge&labelColor=1b1b1f" alt="Status: Currently Building">

<br><br>

<img src="https://img.shields.io/badge/1-NOT%20OUT-6e7681?style=flat-square&labelColor=1b1b1f" alt="Not out">
<img src="https://img.shields.io/badge/%E2%9E%9C-2b2b30?style=flat-square" alt="">
<img src="https://img.shields.io/badge/2-CURRENTLY%20BUILDING-FFB000?style=flat-square&labelColor=1b1b1f" alt="Currently building">
<img src="https://img.shields.io/badge/%E2%9E%9C-2b2b30?style=flat-square" alt="">
<img src="https://img.shields.io/badge/3-V1%20RELEASE%20OUT-3a3a40?style=flat-square&labelColor=1b1b1f" alt="V1 release out">

<br><br>

<img src="https://img.shields.io/badge/Indexed%20pages-200k%2B-00E5FF?style=for-the-badge&labelColor=1b1b1f" alt="200k+ indexed pages">
<img src="https://img.shields.io/badge/License-MIT-3fb950?style=for-the-badge&labelColor=1b1b1f" alt="MIT License">
<img src="https://img.shields.io/badge/Tracking-NONE-7D4698?style=for-the-badge&labelColor=1b1b1f&logo=torproject&logoColor=white" alt="No tracking">

<br>

<img src="https://img.shields.io/badge/Python-3776AB?style=flat-square&logo=python&logoColor=white" alt="Python">
<img src="https://img.shields.io/badge/SQLite-003B57?style=flat-square&logo=sqlite&logoColor=white" alt="SQLite">
<img src="https://img.shields.io/badge/Linux-FCC624?style=flat-square&logo=linux&logoColor=black" alt="Linux">
<img src="https://img.shields.io/badge/NixOS-5277C3?style=flat-square&logo=nixos&logoColor=white" alt="NixOS">

<br><br>

**If you like this project, please leave a star. It helps a lot.**

</div>

---

## Table of Contents

- [About](#about)
- [Status](#status)
- [Features](#features)
- [How it works](#how-it-works)
- [Run it yourself](#run-it-yourself)
- [Contributing](#contributing)
- [License](#license)
- [Donate](#donate)
- [Contact](#contact)

- [SudoSeek Website #1](https://pepperlinux.github.io/SudoSeek/)

---

## About

**SudoSeek is a highly secure search engine with 200k indexed pages and counting.**

Big search engines are built for everyone, so the pages that hackers, OSINT researchers, Linux users and developers actually need get buried under ads and spam. SudoSeek goes the other way. It crawls a hand-picked set of sources (security research, OSINT guides, privacy tools, Linux wikis and coding docs), filters out the junk, and makes the good stuff searchable.

It is free and open source, and it is built with privacy in mind from the start.

---

## Status

| | |
|:--|:--|
| **Current stage** | Currently Building |
| **V1 Release** | Not out yet |
| **Index size** | 200k+ pages and growing |

**Roadmap**

- [x] Crawler with spam and junk filtering
- [x] 200k+ pages indexed
- [x] Search index (SQLite full-text search)
- [x] Landing page with the glass search bar
- [ ] Results page
- [ ] Faster ranking and better results
- [ ] Self-hosting guide
- [ ] **V1 Release**

---

## Features

- **Made for the niche:** security, OSINT, privacy, Linux and coding sources first.
- **Spam and junk filtering:** thin pages, link farms, keyword stuffing and duplicates are dropped before they reach the index.
- **Privacy first:** no accounts, no ads, no tracking, and no logging of searches.
- **Fast:** full-text search with ranking, built on SQLite FTS5.
- **Polite crawler:** obeys `robots.txt` and rate limits every site.
- **Open source:** read the code, run your own copy, send a pull request.

---

## How it works

```text
sites.txt  ->  crawler  ->  spam / junk filter  ->  index.jsonl  ->  search index  ->  SudoSeek
```

1. **Crawl:** the crawler visits the sites listed in `sites.txt`, one after another.
2. **Filter:** every page gets a junk score, and spam, thin and duplicate pages are dropped.
3. **Save:** the good pages are saved to `index.jsonl` (URL, title, description, text).
4. **Search:** the pages are loaded into a full-text index and ranked, with title matches counting the most.

---



---

## Contributing

Ideas, bug reports and pull requests are welcome. Good places to start:

- suggest good sites for the index
- report junk or spam that slips through the filter
- help with the results page and ranking

---

## License

This project is released under the **MIT License**. You can use, copy, modify and share it, as long as you keep the license notice. See the [`LICENSE`](LICENSE) file for details.

---

<div align="center">

## Donate

<img src="https://img.shields.io/badge/DONATE-WITH%20MONERO-FF6600?style=for-the-badge&logo=monero&logoColor=white" alt="Donate with Monero">

**Support the project with XMR.** No account, no sign up, no tracking.

```text
89u6cNsnQr9b1T5H258csVK77ZiD5Vigq9LjucEBZE4shjmnpt3otUpRLtKZ5rpc3o9fahFre6S8XHbUFhoXvpg8FBFTbu4
```

<sub>Donations are never expected. A star on the repo helps just as much.</sub>

</div>

---

## Contact

- Support email (Tuta): `unlr_Suppor_t@tuta.io`
- Don't have a Tuta account? [Sign up here](https://app.tuta.com/signup?ref=QWFsVDlEeG0&s=0)
- All my links: [linktr.ee/pepperlinux](https://linktr.ee/pepperlinux)

<div align="center">

<sub>Made by <a href="https://github.com/PepperLinux">PepperLinux</a></sub>

</div>
