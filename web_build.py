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
root rootapp.com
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
Actu https://actu.fr/
Allegro https://allegro.pl/
Ameblo https://ameblo.jp/
Apnews https://apnews.com/
Internet Archive https://archive.org/
Archive of Our Own https://archiveofourown.org/
AS https://as.com/
Autoplius https://autoplius.lt/
Bakusai https://bakusai.com/
Beboo https://beboo.ru/
Bild https://bild.de/
Cardgames https://cardgames.io/
Character https://character.ai/
ChatGPT https://chatgpt.com/
Claude https://claude.ai/
Clever https://clever.com/
Cookpad https://cookpad.com/
Cricbuzz https://cricbuzz.com/
Dcinside https://dcinside.com/
Discord https://discord.com/
Divar https://divar.ir/
Docomo https://docomo.ne.jp/
DuckDuckGo https://duckduckgo.com/
Dzen https://dzen.ru/
Ekstrabladet https://ekstrabladet.dk/
Elmundo https://elmundo.es/
Elpais https://elpais.com/
Emaktab https://emaktab.uz/
Ewaybillgst https://ewaybillgst.gov.in/
Examinationservices https://examinationservices.nic.in/
Facebook https://facebook.com/
Fast.com https://fast.com/
Fmkorea https://fmkorea.com/
Wikipedia (FR) https://fr.wikipedia.org/
Gamewith https://gamewith.jp/
Genius https://genius.com/
GitHub https://github.com/
Groww https://groww.in/
Gsmarena https://gsmarena.com/
Humoruniv https://humoruniv.com/
Indiamart https://indiamart.com/
Inven https://inven.co.kr/
itch.io https://itch.io/
Kahoot! https://kahoot.it/
Kakuyomu https://kakuyomu.jp/
Letterboxd https://letterboxd.com/
Lichess https://lichess.org/
Linktree https://linktr.ee/
Litnet https://litnet.com/
Mail.ru https://mail.ru/
Mechacomic https://mechacomic.jp/
Naver https://naver.com/
Note https://note.com/
Nova https://nova.rs/
Nz https://nz.ua/
OK.ru https://ok.ru/
Okdiario https://okdiario.com/
Olx https://olx.pl/
People https://people.com/
Piccoma https://piccoma.com/
Pikabu https://pikabu.ru/
Pixabay https://pixabay.com/
Blooket https://play.blooket.com/
Pmkisan https://pmkisan.gov.in/
Poki https://poki.com/
Prom https://prom.ua/
PubMed https://pubmed.ncbi.nlm.nih.gov/
Quizlet https://quizlet.com/
Ruliweb https://ruliweb.com/
Scratch https://scratch.mit.edu/
Brave Search https://search.brave.com/
Rakuten Search https://search.rakuten.co.jp/
SHEIN https://shein.com/
Shopee https://shopee.co.id/
Shopify https://shopify.com/
Sinoptik https://sinoptik.ua/
Skelbiu https://skelbiu.lt/
SS.com https://ss.com/
Starlink https://starlink.com/
Steam Community https://steamcommunity.com/
Steam Store https://store.steampowered.com/
Supercell Store https://store.supercell.com/
Suumo https://suumo.jp/
Syosetu https://syosetu.org/
Telegram https://t.me/
Tabelog https://tabelog.com/
Tabletki https://tabletki.ua/
Telegram https://telegram.me/
Tenki https://tenki.jp/
Theqoo https://theqoo.net/
Torob https://torob.com/
Turbo https://turbo.az/
Uchi https://uchi.ru/
VK https://vk.ru/
Vnexpress https://vnexpress.net/
Wayground https://wayground.com/
Weather https://weather.com/
Weathernews https://weathernews.jp/
Wise https://wise.com/
Wordwall https://wordwall.net/
1mg https://www.1mg.com/
24h https://www.24h.com.vn/
3bmeteo https://www.3bmeteo.com/
Aajtak https://www.aajtak.in/
ABC https://www.abc.es/
Absher https://www.absher.sa/
Accuweather https://www.accuweather.com/
Action https://www.action.com/
AD https://www.ad.nl/
Adobe https://www.adobe.com/
Aftonbladet https://www.aftonbladet.se/
Agoda https://www.agoda.com/
AliExpress https://www.aliexpress.com/
Alphapolis https://www.alphapolis.co.jp/
Amazon https://www.amazon.com/
Ancestry https://www.ancestry.com/
Aparat https://www.aparat.com/
Apple https://www.apple.com/
Argos https://www.argos.co.uk/
ASOS https://www.asos.com/
Bancodevenezuela https://www.bancodevenezuela.com/
BBC https://www.bbc.com/
Best Buy https://www.bestbuy.com/
Bfmtv https://www.bfmtv.com/
Biblegateway https://www.biblegateway.com/
Bikewale https://www.bikewale.com/
Bilibili https://www.bilibili.com/
Bing https://www.bing.com/
bol https://www.bol.com/
Booking https://www.booking.com/
BT https://www.bt.dk/
Calculator https://www.calculator.net/
Capcut https://www.capcut.com/
Cardekho https://www.cardekho.com/
Cardmarket https://www.cardmarket.com/
Carsensor https://www.carsensor.net/
CBS News https://www.cbsnews.com/
Cdiscount https://www.cdiscount.com/
Chess.com https://www.chess.com/
Choiceadvantage https://www.choiceadvantage.com/
Clarin https://www.clarin.com/
Cmoa https://www.cmoa.jp/
CNBC https://www.cnbc.com/
CNN https://www.cnn.com/
Cnnbrasil https://www.cnnbrasil.com.br/
Corriere https://www.corriere.it/
Costco https://www.costco.com/
Coupang https://www.coupang.com/
Craigslist https://www.craigslist.org/
Crazygames https://www.crazygames.com/
Cricinfo https://www.cricinfo.com/
Curseforge https://www.curseforge.com/
Dafont https://www.dafont.com/
Dagbladet https://www.dagbladet.no/
Daily Mail https://www.dailymail.com/
Dailymotion https://www.dailymotion.com/
DeviantArt https://www.deviantart.com/
Digikala https://www.digikala.com/
Diretta https://www.diretta.it/
Discogs https://www.discogs.com/
Disney+ https://www.disneyplus.com/
Dogdrip https://www.dogdrip.net/
Dropbox https://www.dropbox.com/
Dzexams https://www.dzexams.com/
eBay https://www.ebay.com/
Ecosia https://www.ecosia.org/
Eenadu https://www.eenadu.net/
Elconfidencial https://www.elconfidencial.com/
Elcorteingles https://www.elcorteingles.es/
Eleconomista https://www.eleconomista.es/
Elespanol https://www.elespanol.com/
Eltiempo https://www.eltiempo.es/
Emag https://www.emag.ro/
Epic Games https://www.epicgames.com/
ESPN https://www.espn.com/
Etsy https://www.etsy.com/
Expressen https://www.expressen.se/
Filmweb https://www.filmweb.pl/
Finn https://www.finn.no/
Fiverr https://www.fiverr.com/
Flashscore https://www.flashscore.com/
Flightradar24 https://www.flightradar24.com/
Flipkart https://www.flipkart.com/
Focus https://www.focus.de/
Fox News https://www.foxnews.com/
Futbin https://www.futbin.com/
Gazzetta https://www.gazzetta.it/
Gismeteo https://www.gismeteo.ru/
Globo https://www.globo.com/
Goodreads https://www.goodreads.com/
Goodreturns https://www.goodreturns.in/
Google https://www.google.com/
GOV.UK https://www.gov.uk/
Haberler https://www.haberler.com/
HLN https://www.hln.be/
Home Depot https://www.homedepot.com/
Idealista https://www.idealista.com/
Idealo https://www.idealo.de/
Idnes https://www.idnes.cz/
IKEA https://www.ikea.com/
Ilfattoquotidiano https://www.ilfattoquotidiano.it/
Ilmessaggero https://www.ilmessaggero.it/
Ilmeteo https://www.ilmeteo.it/
iLovePDF https://www.ilovepdf.com/
Iltalehti https://www.iltalehti.fi/
IMDb https://www.imdb.com/
Immobiliare https://www.immobiliare.it/
Indeed https://www.indeed.com/
Index https://www.index.hr/
Infobae https://www.infobae.com/
Irctc https://www.irctc.co.in/
IXL https://www.ixl.com/
Jagran https://www.jagran.com/
Jalan https://www.jalan.net/
JCPenney https://www.jcpenney.com/
Jusbrasil https://www.jusbrasil.com.br/
Justdial https://www.justdial.com/
Jutarnji https://www.jutarnji.hr/
JW.org https://www.jw.org/
Kicker https://www.kicker.de/
Kleinanzeigen https://www.kleinanzeigen.de/
Kohl's https://www.kohls.com/
Kooora https://www.kooora.com/
Lanacion https://www.lanacion.com.ar/
Larazon https://www.larazon.es/
Lavanguardia https://www.lavanguardia.com/
Leboncoin https://www.leboncoin.fr/
Lecturas https://www.lecturas.com/
LEGO https://www.lego.com/
Lemonde https://www.lemonde.fr/
Lequipe https://www.lequipe.fr/
Leroymerlin https://www.leroymerlin.es/
LinkedIn https://www.linkedin.com/
Liverpool https://www.liverpool.com.mx/
Livescore https://www.livescore.com/
Lowe's https://www.lowes.com/
Macy's https://www.macys.com/
MakeMyTrip https://www.makemytrip.com/
Marca https://www.marca.com/
Marksandspencer https://www.marksandspencer.com/
Marktplaats https://www.marktplaats.nl/
Mediaexpert https://www.mediaexpert.pl/
Mercado Libre https://www.mercadolibre.com.mx/
Mercado Livre https://www.mercadolivre.com.br/
Merriam Webster https://www.merriam-webster.com/
Meta https://www.meta.com/
Xiaomi https://www.mi.com/
Microsoft https://www.microsoft.com/
Moneycontrol https://www.moneycontrol.com/
MSN https://www.msn.com/
Mundodeportivo https://www.mundodeportivo.com/
Myntra https://www.myntra.com/
N Tv https://www.n-tv.de/
Naukri https://www.naukri.com/
Navitime https://www.navitime.co.jp/
NBC News https://www.nbcnews.com/
NDTV https://www.ndtv.com/
Netflix https://www.netflix.com/
Nexus Mods https://www.nexusmods.com/
Nfse https://www.nfse.gov.br/
Nike https://www.nike.com/
Nikkansports https://www.nikkansports.com/
Nikkei https://www.nikkei.com/
Ninisite https://www.ninisite.com/
Novinky https://www.novinky.cz/
NU.nl https://www.nu.nl/
The New York Times https://www.nytimes.com/
Onet https://www.onet.pl/
Otomoto https://www.otomoto.pl/
Otto https://www.otto.de/
Ouest France https://www.ouest-france.fr/
Ozon https://www.ozon.ru/
Paramount+ https://www.paramountplus.com/
PayPal https://www.paypal.com/
Pinterest https://www.pinterest.com/
pixiv https://www.pixiv.net/
PlayStation https://www.playstation.com/
Prime Video https://www.primevideo.com/
Programme Tv https://www.programme-tv.net/
Promiedos https://www.promiedos.com.ar/
Property24 https://www.property24.com/
Protothema https://www.protothema.gr/
Quora https://www.quora.com/
Redbus https://www.redbus.in/
Reddit https://www.reddit.com/
Repubblica https://www.repubblica.it/
Researchgate https://www.researchgate.net/
Rightmove https://www.rightmove.co.uk/
Roblox https://www.roblox.com/
Rrbapply https://www.rrbapply.gov.in/
Sahibinden https://www.sahibinden.com/
Samsung https://www.samsung.com/
Screener https://www.screener.in/
Scribd https://www.scribd.com/
Seznam https://www.seznam.cz/
Shopsy https://www.shopsy.in/
Sinsay https://www.sinsay.com/
Skroutz https://www.skroutz.gr/
Smythstoys https://www.smythstoys.com/
Snapchat https://www.snapchat.com/
Sofascore https://www.sofascore.com/
Sondakika https://www.sondakika.com/
Sozcu https://www.sozcu.com.tr/
Speedtest https://www.speedtest.net/
Spiegel https://www.spiegel.de/
Spotify https://www.spotify.com/
Starfall https://www.starfall.com/
Staseraintv https://www.staseraintv.com/
Subito https://www.subito.it/
Suruga Ya https://www.suruga-ya.jp/
T Online https://www.t-online.de/
Target https://www.target.com/
Temu https://www.temu.com/
Tgju https://www.tgju.org/
The Guardian https://www.theguardian.com/
Threads https://www.threads.com/
TikTok https://www.tiktok.com/
TradingView https://www.tradingview.com/
Trendyol https://www.trendyol.com/
Turkiye https://www.turkiye.gov.tr/
Twitch https://www.twitch.tv/
Typing https://www.typing.com/
Uniqlo https://www.uniqlo.com/
Uol https://www.uol.com.br/
UPS https://www.ups.com/
Vanityfair https://www.vanityfair.it/
Varzesh3 https://www.varzesh3.ir/
VG https://www.vg.no/
Vinted https://www.vinted.fr/
Walmart https://www.walmart.com/
Wattpad https://www.wattpad.com/
Welt https://www.welt.de/
WhatsApp https://www.whatsapp.com/
Wowhead https://www.wowhead.com/
WP https://www.wp.pl/
Xbox https://www.xbox.com/
Yahoo https://www.yahoo.com/
Zalando https://www.zalando.de/
Zearn https://www.zearn.org/
Zedge https://www.zedge.net/
Zillow https://www.zillow.com/
X https://x.com/
Yandex https://ya.ru/
Yandex https://yandex.com/
Zoom https://zoom.us/
Zozo https://zozo.jp/
Lazada https://www.lazada.co.id/
Destentor https://www.destentor.nl/
Knigavuhe https://knigavuhe.org/
Flickr https://www.flickr.com/
Bsky https://bsky.app/
Albumaty https://www.albumaty.com/
Journaldesfemmes https://www.journaldesfemmes.fr/
Famikura Store https://famikura-store.jp/
Rezultati https://www.rezultati.com/
Mercadopago https://www.mercadopago.com.ar/
Nissen https://www.nissen.co.jp/
Commonlit https://www.commonlit.org/
Minecraft https://www.minecraft.net/
Portaltemponovo https://www.portaltemponovo.com.br/
Rakuten Sec https://www.rakuten-sec.co.jp/
Uafix https://uafix.net/
Askul https://www.askul.co.jp/
Delfi https://www.delfi.lt/
Gaana https://gaana.com/
Investing https://www.investing.com/
Allgabar https://allgabar.com/
Tvazteca https://www.tvazteca.com/
Minkabu https://minkabu.jp/
Eldestapeweb https://www.eldestapeweb.com/
Chess Results https://chess-results.com/
Sbisec https://www.sbisec.co.jp/
Chip https://www.chip.de/
Caf https://www.caf.fr/
Mangalik https://mangalik.net/
Teacherspayteachers https://www.teacherspayteachers.com/
Buyee https://buyee.jp/
Vseosvita https://vseosvita.ua/
Euro https://www.euro.com.pl/
Notitimba https://notitimba.com/
Farpost https://www.farpost.ru/
Njp https://njp.gov.pk/
Epicentrk https://epicentrk.ua/
Sportschau https://www.sportschau.de/
Bama https://bama.ir/
Lefigaro https://www.lefigaro.fr/
Terra https://www.terra.com.br/
Shopier https://www.shopier.com/
Felissimo https://www.felissimo.co.jp/
Tradingeconomics https://tradingeconomics.com/
Whitepages https://www.whitepages.com/
Livemint https://www.livemint.com/
Scopus https://www.scopus.com/
Scoalarutiera https://www.scoalarutiera.ro/
Orange https://www.orange.fr/
Wolvden https://www.wolvden.com/
Ilmattino https://www.ilmattino.it/
Hochi https://hochi.news/
Vecernji https://www.vecernji.hr/
Abadis https://abadis.ir/
Prodoctorov https://prodoctorov.ru/
Transfermarkt https://www.transfermarkt.com/
Coinmarketcap https://coinmarketcap.com/
Ankergames https://ankergames.net/
Hp https://www.hp.com/
Autoscout24 https://www.autoscout24.it/
Sainsburys https://www.sainsburys.co.uk/
Rustore https://www.rustore.ru/
Ruta1000 https://www.ruta1000.com.ar/
Cbr https://www.cbr.com/
Set https://www.set.or.th/
Shazam https://www.shazam.com/
Dhl https://www.dhl.com/
Chichi Pui https://www.chichi-pui.com/
Daum https://daum.net/
Instamatch24 https://instamatch24.com/
Udn https://udn.com/
Usatoday https://www.usatoday.com/
Xgroovy https://xgroovy.com/
Tdgall https://tdgall.com/
Falabella https://www.falabella.com/
Shop https://shop.com/
Musasi https://www.musasi.jp/
Profesia https://www.profesia.sk/
Myiq https://myiq.com/
Politico https://www.politico.com/
Bobaedream https://bobaedream.co.kr/
Padlet https://padlet.com/
Tinkercad https://www.tinkercad.com/
Dmm https://www.dmm.com/
Sport https://sport.es/
Onedio https://onedio.com/
Sports https://sports.ru/
Aryion https://aryion.com/
Abola https://www.abola.pt/
Bigbadtoystore https://www.bigbadtoystore.com/
Nitori Net https://www.nitori-net.jp/
Freemeteo https://freemeteo.gr/
Francetravail https://www.francetravail.fr/
Rtve https://rtve.es/
Rugbyrama https://www.rugbyrama.fr/
Kipascommunity https://kipascommunity.com/
Trovaprezzi https://www.trovaprezzi.it/
Ozbargain https://www.ozbargain.com.au/
Alza https://alza.sk/
Spacebattles https://forums.spacebattles.com/
Jysk https://jysk.pl/
Parismatch https://www.parismatch.com/
Guard https://guard.io/
Maxpreps https://www.maxpreps.com/
E Jumbo https://www.e-jumbo.gr/
Cdm https://www.cdm.me/
Nordkurier https://www.nordkurier.de/
Tuttocampo https://www.tuttocampo.it/
Dreammail https://www.dreammail.jp/
Parivahan https://parivahan.gov.in/
Sekai Kabuka https://sekai-kabuka.com/
Gifi https://www.gifi.fr/
Mybsn https://www.mybsn.com.my/
Sumo https://www.sumo.or.jp/
Movieweb https://movieweb.com/
Economictimes https://economictimes.com/
Etrain https://etrain.info/
Vivo https://www.vivo.com/
Vkvideo https://vkvideo.ru/
Blinkit https://blinkit.com/
Is https://www.is.fi/
Setn https://www.setn.com/
Vehicleinfo https://vehicleinfo.app/
Digilocker https://www.digilocker.gov.in/
Comfy https://comfy.ua/
Goodhousekeeping https://www.goodhousekeeping.com/
Arabam https://www.arabam.com/
Persagg https://www.persagg.com/
Personal https://www.personal.com.ar/
Onboardicafe https://onboardicafe.com/
Kabutan https://kabutan.jp/
Metal Archives https://www.metal-archives.com/
Pointtown https://www.pointtown.com/
Teacherease https://www.teacherease.com/
World https://store.world.co.jp/
Lpga https://www.lpga.or.jp/
Skysports https://www.skysports.com/
Baycrews https://baycrews.jp/
Bankofamerica https://www.bankofamerica.com/
Ayhal https://ayhal.com/
Newsweek https://www.newsweek.com/
Royalmail https://www.royalmail.com/
Interia https://www.interia.pl/
Roshy https://roshy.tv/
Musangwinstabil https://musangwinstabil.com/
Fojik https://fojik.com/
Semana https://www.semana.com/
Poshmark https://poshmark.com/
Americanas https://www.americanas.com.br/
Businessinsider https://www.businessinsider.com/
Yomiuri https://www.yomiuri.co.jp/
Xfinity https://www.xfinity.com/
Apartments https://www.apartments.com/
20minutes https://www.20minutes.fr/
24sata https://www.24sata.hr/
Ici https://www.ici.fr/
Gamestop https://www.gamestop.com/
Xsuboo https://xsuboo.com/
Immobilienscout24 https://www.immobilienscout24.de/
Talkie Ai https://www.talkie-ai.com/
Enthdf https://enthdf.fr/
Meteored https://www.meteored.cl/
Raiplay https://www.raiplay.it/
Mayoclinic https://www.mayoclinic.org/
Thepioneerwoman https://www.thepioneerwoman.com/
Gitlab https://gitlab.com/
Last https://www.last.fm/
X Alarab https://x-alarab.com/
Blick https://www.blick.ch/
Censor https://censor.net/
Zoomit https://www.zoomit.ir/
Livedoor https://news.livedoor.com/
Rst https://rst.ua/
Sabah https://sabah.com.tr/
Farfetch https://www.farfetch.com/
Fardayetaze https://www.fardayetaze.ir/
Tasnimnews https://www.tasnimnews.ir/
Slobodnadalmacija https://slobodnadalmacija.hr/
Hurriyet https://www.hurriyet.com.tr/
Stern https://www.stern.de/
Laposte https://www.laposte.fr/
Southernliving https://www.southernliving.com/
Odatv https://www.odatv.com/
Biletinial https://biletinial.com/
Arbeitsagentur https://www.arbeitsagentur.de/
Bodgirls https://bodgirls.com/
Samusar https://www.samusar.com/
Timeanddate https://www.timeanddate.com/
Solodeportes https://www.solodeportes.com.ar/
Ncert https://ncert.nic.in/
Belk https://www.belk.com/
Learncbse https://www.learncbse.in/
Athome https://www.athome.com/
Britannica https://www.britannica.com/
Gob https://www.anses.gob.ar/
Atlassian https://www.atlassian.com/
Pomorska https://pomorska.pl/
Gogoroyal https://gogoroyal.com/
Fanpage https://www.fanpage.it/
Faceit https://www.faceit.com/
Nefes https://www.nefes.com.tr/
Reliancedigital https://www.reliancedigital.in/
Oceans Nadia https://oceans-nadia.com/
Jugandoonline https://www.jugandoonline.com.ar/
Easyjet https://www.easyjet.com/
Yaklass https://www.yaklass.ru/
Booklive https://booklive.jp/
Lectio https://www.lectio.dk/
Indiapost https://www.indiapost.gov.in/
Stylo https://stylo.pk/
Sporza https://sporza.be/
Loigiaihay https://loigiaihay.com/
Telegraphindia https://www.telegraphindia.com/
Dizy https://www.dizy.com/
Mir Chitki https://mir-chitki.ru/
Orf https://orf.at/
Terabox https://www.terabox.app/
Entekhab https://www.entekhab.ir/
Alexisqwuintal https://alexisqwuintal.com/
Alexisbanner https://alexisbanner.com/
Eitaa https://eitaa.com/
Formula1 https://www.formula1.com/
Canadiantire https://www.canadiantire.ca/
Purepeople https://www.purepeople.com/
Alkosto https://www.alkosto.com/
Cimri https://www.cimri.com/
Tujugada https://www.tujugada.com.ar/
Funda https://www.funda.nl/
Gekso https://www.gekso.org/
Bahesab https://www.bahesab.ir/
Showroomprive https://www.showroomprive.com/
Record https://www.record.pt/
Vatanbilgisayar https://www.vatanbilgisayar.com/
Fischipedia https://fischipedia.org/
Rottentomatoes https://www.rottentomatoes.com/
Kanald https://www.kanald.com.tr/
Torn https://www.torn.com/
Deporvillage https://www.deporvillage.com/
Boticario https://www.boticario.com.br/
Ibispaint https://ibispaint.com/
Collider https://collider.com/
Boursorama https://www.boursorama.com/
Mudah https://www.mudah.my/
Liquipedia https://liquipedia.net/
Catawiki https://www.catawiki.com/
Tokubai https://tokubai.co.jp/
Pokemoncenter Online https://www.pokemoncenter-online.com/
Lidl https://www.lidl.de/
Lenovo https://www.lenovo.com/
Nfl https://www.nfl.com/
Ygosu https://ygosu.com/
Cafebazaar https://cafebazaar.ir/
Riovagas https://riovagas.com.br/
Giga https://www.giga.de/
Bussimulator https://bussimulator.id/
Independent https://www.independent.ie/
Skyscanner https://www.skyscanner.it/
Resultadofacil https://www.resultadofacil.com.br/
Sanook https://www.sanook.com/
Anoboy https://anoboy.at/
Mediaworld https://www.mediaworld.it/
Att https://www.att.com/
Wiki Masters https://www.wiki-masters.com/
Stipepay https://stipepay.com/
Semprot https://www.semprot.com/
Seloger https://www.seloger.com/
Eduvulcan https://eduvulcan.pl/
Ixigo https://www.ixigo.com/
Bellemaison https://www.bellemaison.jp/
Namasha https://www.namasha.com/
Adorocinema https://www.adorocinema.com/
Kino Teatr https://www.kino-teatr.ru/
Zellbury https://zellbury.com/
Epfo https://www.epfo.gov.in/
Pagibigfundservices https://www.pagibigfundservices.com/
Wurmz https://wurmz.net/
Narto Drama https://narto-drama.com/
Freevideo https://freevideo.cz/
Crunchyroll https://www.crunchyroll.com/
Nykaafashion https://www.nykaafashion.com/
Gimkit https://www.gimkit.com/
Quillbot https://quillbot.com/
Rolimons https://www.rolimons.com/
Kavak https://www.kavak.com/
Aceimg https://aceimg.com/
Udiseplus https://udiseplus.gov.in/
Rbc https://www.rbc.ua/
My https://my.gov.uz/
Tfl https://tfl.gov.uk/
Wuytg https://wuytg.com/
Modrinth https://modrinth.com/
Rubika https://rubika.ir/
Doordash https://www.doordash.com/
Friv https://www.friv.com/
Avjb https://avjb.com/
Tkmaxx https://www.tkmaxx.com/
Cbc https://www.cbc.ca/
Deepl https://www.deepl.com/
Justwatch https://www.justwatch.com/
Buumal https://www.buumal.com/
Skai https://www.skai.gr/
Fravega https://www.fravega.com/
Pagina12 https://www.pagina12.com.ar/
Monotaro https://www.monotaro.com/
Xseenx https://xseenx.com/
Labanquepostale https://www.labanquepostale.fr/
Br https://www.br.de/
Curiowhisper https://curiowhisper.com/
Prochepetsk https://prochepetsk.ru/
Nypost https://nypost.com/
Adult Machiko https://adult-machiko.com/
Adselect https://adselect.net/
Cmjornal https://www.cmjornal.pt/
Turnitin https://www.turnitin.com/
Ddd Smart https://ddd-smart.net/
Cabelas https://www.cabelas.com/
Adidas https://www.adidas.com/
Movieboxpro https://www.movieboxpro.app/
Soha https://soha.vn/
Allyonobonus https://allyonobonus.net/
Bustimes https://bustimes.org/
Sejda https://www.sejda.com/
Nan Net https://nan-net.com/
Distrokid https://distrokid.com/
Juntadeandalucia https://www.juntadeandalucia.es/
Delhivery https://www.delhivery.com/
Klickpin https://klickpin.com/
Lootjestrekken https://www.lootjestrekken.nl/
Neshan https://neshan.org/
Sporcle https://www.sporcle.com/
Fr https://www.fr.de/
Ninogaming https://ninogaming.com/
Niconsul https://niconsul.com/
Livepriceofgold https://www.livepriceofgold.com/
Livesport https://www.livesport.cz/
Baomoi https://baomoi.com/
Liveworksheets https://www.liveworksheets.com/
Upwork https://www.upwork.com/
Znews https://znews.vn/
Zmaal https://zmaal.net/
Eurosport https://www.eurosport.fr/
Ioe https://ioe.vn/
Football https://football.ua/
Buzzarab https://buzzarab.com/
Satofull https://www.satofull.jp/
Sofifa https://sofifa.com/
Ilsole24ore https://www.ilsole24ore.com/
Spanishdict https://www.spanishdict.com/
Heroeswm https://www.heroeswm.ru/
Search Io https://search-io.com/
Hollisterco https://www.hollisterco.com/
Surahquran https://surahquran.com/
Supremevalues https://supremevalues.com/
Planetminecraft https://www.planetminecraft.com/
Skechers https://www.skechers.com/
Turskeserije https://turskeserije.tv/
Ratkojat https://www.ratkojat.fi/
Redtape https://redtape.com/
Monkeytype https://monkeytype.com/
Takashimaya https://www.takashimaya.co.jp/
Wordunscrambler https://wordunscrambler.me/
Si https://www.si.com/
Newsit https://www.newsit.gr/
Andpad https://andpad.jp/
Fattoincasadabenedetta https://www.fattoincasadabenedetta.it/
Fashionnova https://www.fashionnova.com/
Beforward https://beforward.jp/
Adliran https://adliran.ir/
Sears https://www.sears.com.mx/
Novelupdates https://www.novelupdates.com/
Reserved https://www.reserved.com/
Ufwindrun https://ufwindrun.com/
Kemer https://kemer.co/
Magazineluiza https://magazineluiza.com.br/
L Tike https://l-tike.com/
Fedex https://www.fedex.com/
Fnac https://www.fnac.com/
Bancoestado https://www.bancoestado.cl/
Thehindu https://www.thehindu.com/
Ppomppu https://ppomppu.co.kr/
Ivi https://www.ivi.ru/
Elmaz https://www.elmaz.com/
Maybank2u https://www.maybank2u.com.my/
Sportbox https://news.sportbox.ru/
Casio https://www.casio.com/
Fantia https://fantia.jp/
Dedeman https://www.dedeman.ro/
Buzzfeed https://www.buzzfeed.com/
Wildberries https://www.wildberries.ru/
Lg https://www.lg.com/
Traveloka https://www.traveloka.com/
Xasiat https://www.xasiat.com/
Autogidas https://autogidas.lt/
Futbollibresgol https://futbollibresgol.pe/
Futbol11 https://futbol11.com/
Springer Link https://link.springer.com/
Typingtest https://www.typingtest.com/
Topky https://www.topky.sk/
Cosme https://www.cosme.net/
Looti https://looti.org/
Thetrainline https://www.thetrainline.com/
Nine https://www.nine.com.au/
Libramemoria https://www.libramemoria.com/
Aqi https://www.aqi.in/
Screenrant https://screenrant.com/
Cbssports https://www.cbssports.com/
Merkur https://www.merkur.de/
Filecoaster https://filecoaster.com/
Prokerala https://www.prokerala.com/
GOV.UK https://www.gov.pl/
Freeconvert https://www.freeconvert.com/
Energy Ua https://energy-ua.info/
Cnnamador https://cnnamador.com/
Hse https://www.hse.de/
Trenitalia https://www.trenitalia.com/
Hs https://www.hs.fi/
Franceinfo https://www.franceinfo.fr/
Redbubble https://www.redbubble.com/
Kabum https://www.kabum.com.br/
Wsj https://www.wsj.com/
Ylilauta https://ylilauta.org/
Ravelry https://www.ravelry.com/
Meinbezirk https://www.meinbezirk.at/
Just Smilenext https://just-smilenext.jp/
Idokep https://www.idokep.hu/
Rediff https://rediff.com/
Walgreens https://www.walgreens.com/
Palcloset https://www.palcloset.jp/
Bldramaturkey https://bldramaturkey.co/
Washingtonpost https://www.washingtonpost.com/
Haremaltin https://www.haremaltin.com/
Sefan https://sefan.ru/
Code https://studio.code.org/
Centraldasapostas https://centraldasapostas.net/
Goldprice https://goldprice.org/
Homecenter https://www.homecenter.com.co/
Dorzeczy https://dorzeczy.pl/
Kinopoisk https://www.kinopoisk.ru/
Eprocure https://www.eprocure.gov.bd/
Work https://www.work.ua/
Fotocasa https://www.fotocasa.es/
Paadars https://paadars.com/
Delish https://www.delish.com/
Gapgpt https://gapgpt.app/
Elcinema https://elcinema.com/
Elcomercio https://elcomercio.pe/
Incometax https://www.incometax.gov.in/
Braiiz https://braiiz.com/
Morrowplay https://morrowplay.com/
Soccervital https://www.soccervital.com/
Marinetraffic https://www.marinetraffic.com/
Muzofond https://muzofond.fm/
Searcheureka https://searcheureka.com/
Timebucks https://timebucks.com/
Marmiton https://www.marmiton.org/
Capitalone https://www.capitalone.com/
Homes https://www.homes.com/
Pozdravok https://www.pozdravok.com/
Fanfox https://fanfox.net/
Gamespot https://gamefaqs.gamespot.com/
Lachainemeteo https://www.lachainemeteo.com/
Vidio https://vidio.com/
Oppo https://www.oppo.com/
Petsmart https://www.petsmart.com/
Mixi https://mixi.jp/
Kemensos https://kemensos.go.id/
Honor https://www.honor.com/
Citapreviadnie https://www.citapreviadnie.es/
Menards https://www.menards.com/
Nhk https://www.nhk.jp/
Mathrubhumi https://www.mathrubhumi.com/
Rome2rio https://www.rome2rio.com/
Change https://www.change.org/
Gamer https://gamer.com.tw/
Tycsports https://www.tycsports.com/
Hilton https://www.hilton.com/
Sakshi https://www.sakshi.com/
Can https://chat.can.az/
Autotrader https://www.autotrader.com/
Deepseek https://chat.deepseek.com/
Arbnaar https://arbnaar.com/
Audible https://www.audible.com/
Tokopedia https://www.tokopedia.com/
Academy https://www.academy.com/
Mgm https://www.mgm.gov.tr/
Carrefour https://www.carrefour.es/
Point News https://point-news.jp/
Elpalaciodehierro https://www.elpalaciodehierro.com/
Empik https://www.empik.com/
Sportskeeda https://www.sportskeeda.com/
Abema https://abema.tv/
Bible https://www.bible.com/
Fujoho https://fujoho.jp/
Azureserv https://azureserv.com/
Lcw https://www.lcw.com/
Spotlightstores https://www.spotlightstores.com/
Bazos https://www.bazos.sk/
Bbcgoodfood https://www.bbcgoodfood.com/
Bbva https://www.bbva.mx/
Fngml https://fngml.com/
Wehkamp https://www.wehkamp.nl/
Tmz https://www.tmz.com/
Goias https://goias.gov.br/
Healthline https://www.healthline.com/
Bpjsketenagakerjaan https://www.bpjsketenagakerjaan.go.id/
Filgoal https://www.filgoal.com/
Sprixportal https://sprixportal.jp/
Gob https://www.imss.gob.mx/
Pepita https://pepita.hu/
Gob https://www.sat.gob.mx/
Joongang https://www.joongang.co.kr/
In https://www.in.gr/
Mydramalist https://mydramalist.com/
Seznamzpravy https://www.seznamzpravy.cz/
Arbada https://www.arbada.com/
Etvbharat https://www.etvbharat.com/
Nicovideo https://www.nicovideo.jp/
Asahi https://www.asahi.com/
Ajio https://www.ajio.com/
Storytv https://storytv.co/
Fortnite https://www.fortnite.com/
Dotloop https://www.dotloop.com/
Estama https://estama.jp/
Itemku https://www.itemku.com/
Myutiitsl https://www.myutiitsl.com/
Ivancity https://ivancity.com/
Mgread https://mgread.io/
Perchance https://perchance.org/
Npci https://www.npci.org.in/
Tudogostoso https://www.tudogostoso.com.br/
Edpuzzle https://edpuzzle.com/
Ssc https://ssc.gov.in/
Sapo https://sapo.pt/
Unieuro https://www.unieuro.it/
Gob https://www.argentina.gob.ar/
Drom https://www.drom.ru/
Iloveimg https://www.iloveimg.com/
Cottonon https://cottonon.com/
Codashop https://www.codashop.com/
Alarabiya https://www.alarabiya.net/
Aa https://www.aa.com/
Muse https://muse.ai/
Chartink https://chartink.com/
Zonaprop https://www.zonaprop.com.ar/
T Mobile https://www.t-mobile.com/
Jeevanpramaan https://jeevanpramaan.gov.in/
365scores https://www.365scores.com/
Nirvam https://nirvam.it/
Mydramawave https://mydramawave.com/
Mitsui Shopping Park https://mitsui-shopping-park.com/
Mesenvies https://www.mesenvies.fr/
Boardgamearena https://boardgamearena.com/
4chan https://boards.4chan.org/
Coinmaster https://coinmaster.com/
Smallpdf https://smallpdf.com/
Creditkarma https://www.creditkarma.com/
99acres https://www.99acres.com/
Miogerak https://miogerak.com/
Startech https://www.startech.com.bd/
Theobjective https://theobjective.com/
Srf https://www.srf.ch/
Ladepeche https://www.ladepeche.fr/
Neopets https://www.neopets.com/
Ziare https://ziare.com/
Gwars https://www.gwars.io/
Letsplayyono https://letsplayyono.com/
Evri https://www.evri.com/
Farming Simulator https://www.farming-simulator.com/
Brinkhertzunjustly https://brinkhertzunjustly.com/
Jio https://www.jio.com/
Rte https://www.rte.ie/
Kurnik https://www.kurnik.pl/
Fnn https://www.fnn.jp/
Garotacomlocal https://garotacomlocal.com/
Instamatch99 https://instamatch99.com/
Udyamregistration https://udyamregistration.gov.in/
Doctolib https://www.doctolib.de/
Alodokter https://www.alodokter.com/
Ipma https://www.ipma.pt/
Daily https://www.daily.co.jp/
Sgxnifty https://sgxnifty.org/
Acesso https://www.acesso.gov.pt/
Madeiramadeira https://www.madeiramadeira.com.br/
Storysaver https://www.storysaver.net/
Au https://www.au.com/
Auto https://auto.ru/
Toasttab https://www.toasttab.com/
Yanmaga https://yanmaga.jp/
Diamond https://diamond.jp/
Jma https://www.jma.go.jp/
Zonatmo https://zonatmo.org/
Myherbalife https://www.myherbalife.com/
Pcmax https://pcmax.jp/
P World https://www.p-world.co.jp/
Agones https://agones.gr/
Remove https://www.remove.bg/
Trulia https://www.trulia.com/
Sfr https://www.sfr.fr/
Nespresso https://www.nespresso.com/
Laredoute https://www.laredoute.fr/
Fullxh https://fullxh.com/
Truecaller https://www.truecaller.com/
Dazn https://www.dazn.com/
Vietnamnet https://vietnamnet.vn/
Danword https://www.danword.com/
Ubereats https://www.ubereats.com/
Realtor https://www.realtor.com/
Mediamarkt https://www.mediamarkt.de/
Infojobs https://www.infojobs.net/
Donga https://www.donga.com/
Ameli https://www.ameli.fr/
Tumblr https://www.tumblr.com/
Aastocks https://www.aastocks.com/
Vietjack https://vietjack.com/
Forocoches https://forocoches.com/
Debenhams https://www.debenhams.com/
Decathlon https://www.decathlon.es/
Vozpopuli https://www.vozpopuli.com/
Doviz https://doviz.com/
Wantgoo https://www.wantgoo.com/
Iol https://iol.co.za/
Madhyamam https://www.madhyamam.com/
Imovelweb https://www.imovelweb.com.br/
Iq https://www.iq.com/
Vijaykarnataka https://vijaykarnataka.com/
Isna https://www.isna.ir/
Chewy https://www.chewy.com/
Playground https://www.playground.ru/
Footballi https://footballi.net/
P Bandai https://p-bandai.jp/
Serasa https://www.serasa.com.br/
Khuiai https://www.khuiai.com/
Ria https://ria.ru/
Porter https://porter.in/
Noon https://www.noon.com/
Footba11 https://footba11.co/
Saramin https://www.saramin.co.kr/
Leetcode https://leetcode.com/
Messenger https://www.messenger.com/
Metacritic https://www.metacritic.com/
Futbol24 https://www.futbol24.com/
Thegioididong https://www.thegioididong.com/
Boardgamegeek https://boardgamegeek.com/
Mumsnet https://www.mumsnet.com/
Variety https://variety.com/
Chefkoch https://www.chefkoch.de/
Tecconcursos https://www.tecconcursos.com.br/
Wayfair https://www.wayfair.com/
Scryfall https://scryfall.com/
Windy https://www.windy.com/
Heyvagroup https://www.heyvagroup.com/
Seg Social https://seg-social.es/
Nate https://nate.com/
Goo Net https://www.goo-net.com/
Cic https://www.cic.fr/
Shutterstock https://www.shutterstock.com/
Shutterfly https://www.shutterfly.com/
Tportal https://www.tportal.hr/
Sephora https://www.sephora.com/
Inps https://www.inps.it/
Bom https://www.bom.gov.au/
Diariouno https://www.diariouno.com.ar/
Diariovasco https://www.diariovasco.com/
Dickssportinggoods https://www.dickssportinggoods.com/
Diariodolitoral https://www.diariodolitoral.com.br/
Sss https://www.sss.gov.ph/
Khanacademy https://www.khanacademy.org/
Unitedcinemas https://www.unitedcinemas.jp/
Hola https://www.hola.com/
Mobiledokan https://www.mobiledokan.co/
Kamigame https://kamigame.jp/
Oasisnet https://oasisnet.app/
Rmf https://www.rmf.fm/
Itatiaia https://www.itatiaia.com.br/
Drikpanchang https://www.drikpanchang.com/
Pokemondb https://pokemondb.net/
Lokmat https://www.lokmat.com/
Shonenjumpplus https://shonenjumpplus.com/
Bongda24h https://bongda24h.vn/
Sudinfo https://www.sudinfo.be/
Alastonsuomi https://alastonsuomi.com/
Futbolfantasy https://www.futbolfantasy.com/
Drawnames https://www.drawnames.com/
Abplive https://www.abplive.com/
Fortnitetracker https://fortnitetracker.com/
Goal https://www.goal.com/
Ihg https://www.ihg.com/
Libero https://www.libero.it/
Myna https://myna.go.jp/
Banki https://www.banki.ru/
Elgiganten https://www.elgiganten.se/
Aniagotuje https://aniagotuje.pl/
Smokva https://www.smokva.com/
Prothomalo https://www.prothomalo.com/
Paziresh24 https://www.paziresh24.com/
Oricon https://www.oricon.co.jp/
Arzdigital https://arzdigital.com/
Technolife https://www.technolife.com/
Gamebanana https://gamebanana.com/
Tn https://tn.com.ar/
Cinemagia https://cinemagia.ro/
Cgbum https://cgbum.com/
Matalan https://www.matalan.co.uk/
Carnival https://www.carnival.com/
Telegraaf https://www.telegraaf.nl/
Themoviedb https://www.themoviedb.org/
Alcopa Auction https://www.alcopa-auction.fr/
Hema https://www.hema.nl/
Havan https://www.havan.com.br/
Codeforces https://codeforces.com/
Victoriassecret https://www.victoriassecret.com/
Championat https://www.championat.com/
Ndr https://www.ndr.de/
Cronista https://www.cronista.com/
Coppel https://www.coppel.com/
Worten https://www.worten.pt/
Online Reservations https://www.online-reservations.com/
Arenaplus https://arenaplus.ph/
Bankbazaar https://www.bankbazaar.com/
Bahn https://www.bahn.de/
Baidu https://www.baidu.com/
Immoweb https://www.immoweb.be/
Teamstoday https://teamstoday.com/
Timestables https://www.timestables.com/
Playhop https://playhop.com/
Showpm https://www.showpm.in/
Chanel https://www.chanel.com/
Webmotors https://www.webmotors.com.br/
Webtoons https://webtoons.com/
Dell https://www.dell.com/
Webnovel https://webnovel.com/
Asus https://www.asus.com/
Abercrombie https://www.abercrombie.com/
Infomoney https://www.infomoney.com.br/
Academia https://www.academia.edu/
Heraldo https://www.heraldo.es/
Warau https://www.warau.jp/
Wetteronline https://www.wetteronline.de/
Almasryalyoum https://www.almasryalyoum.com/
Figma https://www.figma.com/
Uber https://uber.com/
Tweakers https://tweakers.net/
Abhibus https://www.abhibus.com/
Hasznaltauto https://www.hasznaltauto.hu/
Ouedkniss https://www.ouedkniss.com/
Jappy https://www.jappy.com/
Patreon https://www.patreon.com/
Wetransfer https://wetransfer.com/
Zerozero https://www.zerozero.pt/
Steamdb https://steamdb.info/
Vignanam https://vignanam.org/
Harborfreight https://www.harborfreight.com/
Steadfast https://steadfast.com.bd/
Scrabblewordfinder https://scrabblewordfinder.org/
Netkeiba https://netkeiba.com/
Primor https://www.primor.eu/
Nvidia https://www.nvidia.com/
Idrlabs https://www.idrlabs.com/
Britishairways https://www.britishairways.com/
Toprecepty https://www.toprecepty.cz/
Videa https://videa.hu/
Thetimes https://www.thetimes.com/
Ilbe https://ilbe.com/
Wprost https://www.wprost.pl/
Pscube https://www.pscube.jp/
Delgarm https://www.delgarm.com/
Tesco https://www.tesco.com/
Ura https://ura.news/
Epey https://www.epey.com/
Smbc Card https://www.smbc-card.com/
Uidai https://uidai.gov.in/
Leprogres https://www.leprogres.fr/
Dw https://dw.com/
Uta Net https://www.uta-net.com/
Ridigital https://ridigital.org.br/
Druni https://www.druni.es/
Ecer https://www.ecer.com/
Testbook https://testbook.com/
Riyasewana https://riyasewana.com/
Ilgazzettino https://www.ilgazzettino.it/
Yle https://yle.fi/
Svt https://www.svt.se/
Placardefutebol https://www.placardefutebol.com.br/
Asianetnews https://www.asianetnews.com/
Avto https://www.avto.net/
Lavozdegalicia https://www.lavozdegalicia.es/
Horsereality https://www.horsereality.com/
Tim https://www.tim.it/
Passport https://www.passport.gov.ph/
Losandes https://www.losandes.com.ar/
Kia https://www.kia.com/
Thuvienphapluat https://thuvienphapluat.vn/
Poste https://www.poste.it/
Mycorporator https://www.mycorporator.in/
Mijnwoordenboek https://www.mijnwoordenboek.nl/
Link https://link.me/
Nicematin https://www.nicematin.com/
Foreca https://www.foreca.fi/
Njuskalo https://www.njuskalo.hr/
Nowtv https://www.nowtv.com.tr/
Nownews https://www.nownews.com/
Legacy https://www.legacy.com/
Tupi https://www.tupi.fm/
Esocial https://www.esocial.gov.br/
Libertatea https://www.libertatea.ro/
Vercel https://vercel.com/
Yallakora https://www.yallakora.com/
Webassign https://www.webassign.net/
Bodegaaurrera https://www.bodegaaurrera.com.mx/
Primark https://www.primark.com/
Dantri https://dantri.com.vn/
Csfd https://www.csfd.cz/
Naturkita In Harburg https://naturkita-in-harburg.de/
Pccomponentes https://www.pccomponentes.com/
Fsolver https://www.fsolver.fr/
Nba https://www.nba.com/
Soundcloud https://soundcloud.com/
Rtl https://www.rtl.fr/
Thanhnien https://thanhnien.vn/
Instiz https://www.instiz.net/
Cashify https://www.cashify.in/
Mhrs https://mhrs.gov.tr/
Dochord https://www.dochord.com/
Dndbeyond https://www.dndbeyond.com/
Rtvslo https://www.rtvslo.si/
Banesconline https://www.banesconline.com/
Kikkoman https://www.kikkoman.co.jp/
Kijiji https://www.kijiji.ca/
Surveymonkey https://www.surveymonkey.com/
Carfax https://www.carfax.com/
Funnyjunk https://funnyjunk.com/
Very https://www.very.ie/
Irishtimes https://www.irishtimes.com/
Flightaware https://www.flightaware.com/
Hoka https://www.hoka.com/
Allrecipes https://www.allrecipes.com/
Indiarace https://www.indiarace.com/
Iam https://www.iam.gov.sa/
Qvc https://www.qvc.com/
Usps https://www.usps.com/
Medicare https://www.medicare.gov/
Dot St https://www.dot-st.com/
Tiempo https://www.tiempo.com/
Stesti https://www.stesti.cz/
Rokomari https://www.rokomari.com/
Jorudan https://www.jorudan.co.jp/
Ticketmaster https://www.ticketmaster.com/
Mathplayground https://www.mathplayground.com/
Tumadouga https://tumadouga.jp/
Portfolio https://www.portfolio.hu/
Zaiim https://www.zaiim.com/
Bilimclass https://www.bilimclass.kz/
Kiabi https://www.kiabi.com/
Swr https://www.swr.de/
Sporx https://sporx.com/
W3schools https://www.w3schools.com/
Furusato Tax https://www.furusato-tax.jp/
Markt https://www.markt.de/
Bricklink https://www.bricklink.com/
Grok https://grok.com/
Snapp https://snapp.ir/
Biccamera https://www.biccamera.com/
Basspro https://www.basspro.com/
Xskt https://xskt.com.vn/
Xv Ru https://www.xv-ru.com/
Blogger https://www.blogger.com/
Pink https://pink.rs/
Fikfap https://fikfap.com/
Cifraclub https://www.cifraclub.com/
Classificadosx https://www.classificadosx.net/
Faberlic https://faberlic.com/
Onthemarket https://www.onthemarket.com/
Grapee https://grapee.jp/
Southwest https://www.southwest.com/
Skylark https://www.skylark.co.jp/
Zara https://www.zara.com/
Filmstarts https://www.filmstarts.de/
Banglachotikahinii https://www.banglachotikahinii.com/
Borsaitaliana https://www.borsaitaliana.it/
Boots https://www.boots.com/
Graziamagazine https://graziamagazine.com/
Thesun https://www.thesun.co.uk/
Therange https://www.therange.co.uk/
Ansa https://www.ansa.it/
Elle https://www.elle.com/
Palmettostatearmory https://palmettostatearmory.com/
Va https://www.va.gov/
Carwale https://www.carwale.com/
Nextdoor https://nextdoor.com/
Expresso https://expresso.pt/
Prtimes https://prtimes.jp/
Visualcapitalist https://www.visualcapitalist.com/
Notino https://www.notino.pl/
Tagesspiegel https://www.tagesspiegel.de/
Cellphones https://cellphones.com.vn/
Cricketwireless https://www.cricketwireless.com/
Mobile https://mobile.de/
Football360 https://football360.ir/
Nordstrom https://www.nordstrom.com/
Llbean https://www.llbean.com/
Credit Agricole https://www.credit-agricole.fr/
Test Uz https://www.test-uz.ru/
Jbhifi https://www.jbhifi.com.au/
Albumoftheyear https://www.albumoftheyear.org/
Shmu https://www.shmu.sk/
District https://www.district.in/
Aruodas https://aruodas.lt/
Goibibo https://www.goibibo.com/
Sushida https://sushida.net/
Zeta Ai https://zeta-ai.io/
Ladyxena https://www.ladyxena.com/
Alibaba https://alibaba.com/
Studocu https://www.studocu.com/
Bombuj https://www.bombuj.si/
Xxbrits https://www.xxbrits.com/
Emol https://www.emol.com/
Ea https://www.ea.com/
Schwaebische https://www.schwaebische.de/
Lenta https://lenta.ru/
Cadenaser https://cadenaser.com/
Eredmenyek https://www.eredmenyek.com/
Ird https://www.ird.gov.lk/
Frhiys https://frhiys.com/
Rp https://www.rp.pl/
Wunderground https://www.wunderground.com/
Basalam https://basalam.com/
Elperiodico https://elperiodico.com/
Centris https://www.centris.ca/
Astrocade https://www.astrocade.com/
Telewebion https://telewebion.ir/
Wizzair https://www.wizzair.com/
Kakaku https://kakaku.com/
Telex https://telex.hu/
Yna https://www.yna.co.kr/
Chronopost https://www.chronopost.fr/
Findagrave https://www.findagrave.com/
Gta5 Mods https://www.gta5-mods.com/
Kurashiru https://www.kurashiru.com/
Obozrevatel https://www.obozrevatel.com/
Setlist https://www.setlist.fm/
Comfrt https://comfrt.com/
Jcphi https://jcphi.com/
Handelsblatt https://www.handelsblatt.com/
Xanimu https://xanimu.com/
Irecommend https://irecommend.ru/
Scheels https://www.scheels.com/
Oba https://oba.gov.tr/
Uplcm https://uplcm.com/
Ltn https://news.ltn.com.tw/
Jkssb https://jkssb.nic.in/
Esuteru https://blog.esuteru.com/
Sankei https://www.sankei.com/
Uquiz https://uquiz.com/
Emojicombos https://emojicombos.com/
Overleaf https://www.overleaf.com/
Thingiverse https://www.thingiverse.com/
Pokemongo https://pokemongo.com/
Wikiwiki https://wikiwiki.jp/
Rorsky https://play.rorsky.com/
Vluki https://vluki.ru/
Popcornnews https://www.popcornnews.ru/
Onlinetestpad https://onlinetestpad.com/
Yetechnical https://yetechnical.com/
Nexon https://shop.fconline.nexon.com/
Womensecret https://womensecret.com/
Aade https://www.aade.gr/
Lastampa https://www.lastampa.it/
Bikedekho https://www.bikedekho.com/
Lapresse https://www.lapresse.ca/
Vedomosti https://www.vedomosti.ru/
Sodimac https://www.sodimac.cl/
Acehardware https://www.acehardware.com/
Wplay https://wplay.co/
Fantacalcio https://www.fantacalcio.it/
Gala https://www.gala.de/
Sudoku https://sudoku.com/
Ddnavi https://ddnavi.com/
Mondosanita https://www.mondosanita.it/
HBO Max https://www.hbomax.com/
Gosuslugi https://www.gosuslugi.ru/
Informer https://informer.rs/
Onlar https://chat.onlar.az/
Sproutgigs https://sproutgigs.com/
Family https://www.family.co.jp/
Guess https://www.guess.com/
Riverisland https://www.riverisland.com/
Rituals https://www.rituals.com/
Lasprovincias https://www.lasprovincias.es/
Rakuten Card https://www.rakuten-card.co.jp/
Belluna https://belluna.jp/
Slideshare https://www.slideshare.net/
Gap https://www.gap.com/
Makerworld https://makerworld.com/
91mobiles https://www.91mobiles.com/
Healthsherpa https://www.healthsherpa.com/
Coolblue https://www.coolblue.nl/
Cope https://www.cope.es/
Magnific https://www.magnific.com/
Magicbricks https://www.magicbricks.com/
Fcinter1908 https://www.fcinter1908.it/
Faz https://www.faz.net/
Thomann https://www.thomann.de/
Sourceforge https://sourceforge.net/
Filimo https://www.filimo.com/
Practo https://www.practo.com/
Gobid https://www.gobid.co.za/
Pravda https://www.pravda.sk/
Gece https://chat.gece.az/
Naftemporiki https://www.naftemporiki.gr/
Boutique1st https://boutique1st.com/
Wetter https://www.wetter.com/
Biobiochile https://www.biobiochile.cl/
Itemmania https://www.itemmania.com/
Nrk https://www.nrk.no/
Crex https://crex.com/
Rainews https://www.rainews.it/
Myon https://www.myon.com/
Depop https://www.depop.com/
Claro https://www.claro.com.br/
Deti Online https://deti-online.com/
Junaidjamshed https://www.junaidjamshed.com/
Physicsandmathstutor https://www.physicsandmathstutor.com/
Digisport https://www.digisport.ro/
Superpsx https://www.superpsx.com/
Higgsfield https://higgsfield.ai/
Tameteo https://www.tameteo.com/
Orbi https://orbi.kr/
Kumanga https://www.kumanga.com/
Poco https://www.poco.de/
Ynet https://www.ynet.co.il/
Quran https://quran.com/
Togetter https://togetter.com/
Donedeal https://www.donedeal.ie/
Midilibre https://www.midilibre.fr/
Midasbuy https://www.midasbuy.com/
Cloudflare https://www.cloudflare.com/
Ticketnew https://ticketnew.com/
Stylevana https://www.stylevana.com/
Gunbroker https://www.gunbroker.com/
Ipmetradar https://www.ipmetradar.com.br/
Tripadvisor https://www.tripadvisor.com/
Biamusic https://biamusic.ir/
Ridibooks https://ridibooks.com/
Bibliaonline https://www.bibliaonline.com.br/
Ugg https://www.ugg.com/
Johnpyeauctions https://www.johnpyeauctions.co.uk/
Mcdonalds https://www.mcdonalds.com/
Johnlewis https://www.johnlewis.com/
Bigbasket https://www.bigbasket.com/
Aagag https://aagag.com/
Tvtropes https://tvtropes.org/
Creditmutuel https://www.creditmutuel.fr/
Meteo https://www.meteo.gr/
Chavesnamao https://www.chavesnamao.com.br/
Meteociel https://www.meteociel.fr/
Pokepara https://pokepara.jp/
Sudouest https://www.sudouest.fr/
Bankier https://www.bankier.pl/
Redfin https://www.redfin.com/
Auchan https://www.auchan.fr/
Lifo https://www.lifo.gr/
Namemc https://namemc.com/
Gocase https://www.gocase.com.br/
Clasohlson https://www.clasohlson.com/
Kupi https://www.kupi.cz/
Newgrounds https://www.newgrounds.com/
Delta https://www.delta.com/
Yelp https://yelp.com/
Shaalaa https://www.shaalaa.com/
Cp https://cp.sk/
Medex https://medex.com.bd/
Aljazeera https://www.aljazeera.com/
Shop Shimamura https://www.shop-shimamura.com/
Privacy https://privacy.com.br/
Oolveris https://www.oolveris.com/
Lynk https://lynk.id/
Garmin https://www.garmin.com/
Bajajfinserv https://www.bajajfinserv.in/
Free https://free.fr/
Ciceksepeti https://www.ciceksepeti.com/
Quill https://www.quill.org/
Jal https://www.jal.co.jp/
Ros https://www.ros.ie/
Besoccer https://www.besoccer.com/
Donya E Eqtesad https://donya-e-eqtesad.com/
Portaldasfinancas https://www.portaldasfinancas.gov.pt/
20minutos https://www.20minutos.es/
Daraz https://www.daraz.pk/
Icloud https://www.icloud.com/
Thefuse https://www.thefuse.co.za/
Derstandard https://www.derstandard.at/
Mybrt https://www.mybrt.it/
Nsctotal https://www.nsctotal.com.br/
2dehands https://www.2dehands.be/
Enjoei https://www.enjoei.com.br/
Thairath https://www.thairath.co.th/
Rateyourmusic https://rateyourmusic.com/
Andhrajyothy https://www.andhrajyothy.com/
Ma Kko https://ma-kko.com/
Newindianexpress https://www.newindianexpress.com/
Kidsa Z https://www.kidsa-z.com/
Tvspielfilm https://tvspielfilm.de/
Military https://military.eu/
Playinhorse https://playinhorse.com/
Thehill https://thehill.com/
Doz https://www.doz.pl/
Blic https://www.blic.rs/
Gamerxyt https://gamerxyt.com/
Ozone https://www.ozone.bg/
Livehindustan https://www.livehindustan.com/
Rei https://www.rei.com/
Pathofexile https://www.pathofexile.com/
Getyourguide https://www.getyourguide.com/
Giallozafferano https://blog.giallozafferano.it/
Cargurus https://www.cargurus.com/
Nv https://nv.ua/
Mca https://www.mca.gov.in/
Hh https://hh.ru/
Paycomonline https://www.paycomonline.net/
Sisal https://www.sisal.it/
Tantora https://tantora.jp/
Shcilestamp https://www.shcilestamp.com/
Bling https://www.bling.com.br/
Verizon https://www.verizon.com/
Immowelt https://www.immowelt.de/
Binance https://www.binance.com/
Alphatv https://www.alphatv.gr/
Michaels https://www.michaels.com/
Super https://www.super.cz/
Storymax https://storymax.co/
Truepeoplesearch https://www.truepeoplesearch.com/
Ko Fi https://ko-fi.com/
Lioden https://www.lioden.com/
Amarujala https://www.amarujala.com/
Eci https://www.eci.gov.in/
Indianexpress https://indianexpress.com/
Pricecharting https://www.pricecharting.com/
Emojidb https://emojidb.org/
Novel543 https://www.novel543.com/
Tokmanni https://www.tokmanni.fi/
Preply https://preply.com/
Nseindia https://www.nseindia.com/
Npr https://www.npr.org/
Chinatimes https://www.chinatimes.com/
Indiatv https://www.indiatv.in/
Indianrail https://www.indianrail.gov.in/
Indiatoday https://www.indiatoday.in/
Brightree https://brightree.net/
Apollopharmacy https://www.apollopharmacy.in/
Datart https://www.datart.cz/
Stradivarius https://www.stradivarius.com/
Rotowire https://www.rotowire.com/
Eventim https://www.eventim.de/
Royalcaribbean https://www.royalcaribbean.com/
Nobroker https://www.nobroker.in/
Zoopla https://www.zoopla.co.uk/
Attheraces https://attheraces.com/
Destacamos https://www.destacamos.com/
Solitar https://www.solitar.io/
Strava https://www.strava.com/
Aol https://www.aol.com/
Correio24horas https://www.correio24horas.com.br/
Cnbcindonesia https://www.cnbcindonesia.com/
Lider https://www.lider.cl/
Cnnindonesia https://www.cnnindonesia.com/
My Personaltrainer https://www.my-personaltrainer.it/
Centrum24 https://www.centrum24.pl/
Trello https://trello.com/
Dn https://www.dn.se/
Ponta https://www.ponta.jp/
Express https://www.express.co.uk/
Tesla https://www.tesla.com/
Privateproperty https://www.privateproperty.co.za/
Idos https://idos.cz/
Ctvnews https://www.ctvnews.ca/
Tala https://www.tala.ir/
Employeenavigator https://www.employeenavigator.com/
Gama https://gama.ir/
Shop Apotheke https://www.shop-apotheke.com/
Mega https://mega.nz/
Nettiauto https://www.nettiauto.com/
Lululemon https://shop.lululemon.com/
Therapynotes https://www.therapynotes.com/
Parentsquare https://www.parentsquare.com/
Dagospia https://dagospia.com/
Krone https://www.krone.at/
Tvsmotor https://www.tvsmotor.com/
Adevarul https://adevarul.ro/
Mk https://www.mk.ru/
Softonic https://en.softonic.com/
Kinoafisha https://www.kinoafisha.info/
Meteoblue https://www.meteoblue.com/
Intimissimi https://www.intimissimi.com/
Intersport https://www.intersport.fr/
Eldebate https://www.eldebate.com/
Nzherald https://www.nzherald.co.nz/
Sciencedirect https://www.sciencedirect.com/
Confirmtkt https://www.confirmtkt.com/
Klikbca https://klikbca.com/
Covers https://www.covers.com/
Cuisineaz https://www.cuisineaz.com/
Rockstargames https://www.rockstargames.com/
Electrodepot https://www.electrodepot.fr/
Autohero https://www.autohero.com/
Gamma https://gamma.app/
Alo https://www.alo.bg/
Instant Gaming https://www.instant-gaming.com/
Medium https://medium.com/
Wishlink https://www.wishlink.com/
Pex https://pex.jp/
Fragrantica https://www.fragrantica.com/
Pokemon https://www.pokemon.com/
Eldiario https://www.eldiario.es/
Pudelek https://www.pudelek.pl/
Naturabuy https://www.naturabuy.fr/
Hottopic https://www.hottopic.com/
Xataka https://www.xataka.com/
Workman https://workman.jp/
Delhimetrorail https://delhimetrorail.info/
Gob https://www.sunat.gob.pe/
Mybharat https://mybharat.gov.in/
Ukr https://www.ukr.net/
Smartinmate https://www.smartinmate.com/
Ign https://www.ign.com/
Kaufland https://www.kaufland.de/
Mizuhobank https://www.mizuhobank.co.jp/
Infopanel https://infopanel.jp/
Decolar https://www.decolar.com/
Ibps https://www.ibps.in/
Majhinaukri https://majhinaukri.in/
Bathandbodyworks https://www.bathandbodyworks.com/
Manoramaonline https://www.manoramaonline.com/
Chosun https://www.chosun.com/
Bloxfruitsvalues https://bloxfruitsvalues.com/
OpenAI https://openai.com/
Takealot https://www.takealot.com/
Allocine https://www.allocine.fr/
Epsa https://www.epsa.gov.my/
Appmedia https://appmedia.jp/
Mako https://www.mako.co.il/
Promart https://www.promart.pe/
Japanet https://www.japanet.co.jp/
Reklama5 https://reklama5.mk/
Pciconcursos https://www.pciconcursos.com.br/
Yr https://www.yr.no/
Cumhuriyet https://www.cumhuriyet.com.tr/
Tchibo https://www.tchibo.de/
Ledauphine https://www.ledauphine.com/
Microworkers https://www.microworkers.com/
Expedia https://www.expedia.com/
Familysearch https://www.familysearch.org/
Nairaland https://www.nairaland.com/
Aemet https://www.aemet.es/
Tvguia https://www.tvguia.es/
Simepar https://www.simepar.br/
Grammarly https://www.grammarly.com/
Sprintesport https://www.sprintesport.it/
Marutisuzuki https://www.marutisuzuki.com/
Marriott https://www.marriott.com/
Arena https://arena.ai/
Zepto https://www.zepto.com/
Theresanaiforthat https://theresanaiforthat.com/
Polsatnews https://www.polsatnews.pl/
Suno https://suno.com/
Forexfactory https://www.forexfactory.com/
Gazetaprawna https://www.gazetaprawna.pl/
Aiscore https://aiscore.com/
Litmarket https://litmarket.ru/
Blancheporte https://www.blancheporte.fr/
Gmarket https://link.gmarket.co.kr/
Bonprix https://www.bonprix.de/
Scholarships https://scholarships.gov.in/
Jetpunk https://www.jetpunk.com/
Directoalpaladar https://www.directoalpaladar.com/
Navbharatlive https://navbharatlive.com/
Naurok https://naurok.com.ua/
Fdj https://www.fdj.fr/
Ilrestodelcarlino https://www.ilrestodelcarlino.it/
Lanebryant https://www.lanebryant.com/
Musescore https://musescore.com/
Blackfriday https://blackfriday.com/
Momoshop https://www.momoshop.com.tw/
Klix https://www.klix.ba/
Mainichi https://mainichi.jp/
Eiga https://eiga.com/
Detik https://news.detik.com/
Letelegramme https://www.letelegramme.fr/
Letras https://www.letras.com/
Max https://max.ru/
Dr https://www.dr.dk/
Cafef https://cafef.vn/
Istockphoto https://www.istockphoto.com/
Miacademy https://miacademy.co/
Nepremicnine https://www.nepremicnine.net/
Zus https://www.zus.pl/
Ardmediathek https://www.ardmediathek.de/
Hellowork https://www.hellowork.com/
Liberation https://www.liberation.fr/
Partsouq https://partsouq.com/
Geny https://www.geny.com/
Duolingo https://www.duolingo.com/
Tecnomat https://www.tecnomat.it/
Hobbylobby https://www.hobbylobby.com/
Web https://web.de/
Nhs https://www.nhs.uk/
Sklum https://www.sklum.com/
Zerogpt https://www.zerogpt.com/
Portaleargo https://www.portaleargo.it/
Newlook https://www.newlook.com/
Davivienda https://www.davivienda.com/
Nieuwsblad https://www.nieuwsblad.be/
Upbhulekh https://upbhulekh.gov.in/
Ixbt https://www.ixbt.com/
Horoscope https://www.horoscope.com/
Bata https://www.bata.com/
Udemy https://www.udemy.com/
Latamairlines https://www.latamairlines.com/
Mangadex https://mangadex.org/
Tokyodisneyresort https://www.tokyodisneyresort.jp/
Nettavisen https://www.nettavisen.no/
Temp Mail https://temp-mail.org/
Desmos https://www.desmos.com/
Mirror https://www.mirror.co.uk/
Chiikawamarket https://chiikawamarket.jp/
Leparisien https://www.leparisien.fr/
Vimeo https://vimeo.com/
Sooplive https://www.sooplive.com/
Zdfheute https://www.zdfheute.de/
Kotsovolos https://www.kotsovolos.gr/
Airbnb https://www.airbnb.com/
Gegen Hartz https://www.gegen-hartz.de/
Onlinejobs https://www.onlinejobs.ph/
Blocket https://www.blocket.se/
Tcgplayer https://www.tcgplayer.com/
Tsn https://tsn.ua/
Fullcast https://fullcast.jp/
Kurir https://www.kurir.rs/
Tagesschau https://www.tagesschau.de/
Rynekzdrowia https://www.rynekzdrowia.pl/
Tezenis https://www.tezenis.com/
Tff https://www.tff.org/
Trepy https://www.trepy.jp/
Turboscribe https://turboscribe.ai/
Geneanet https://www.geneanet.org/
Car https://www.car.gr/
Studentaid https://studentaid.gov/
Joinindianarmy https://joinindianarmy.nic.in/
Walkerplus https://www.walkerplus.com/
Justpaste https://justpaste.id/
Solitaired https://solitaired.com/
Gsrtc https://www.gsrtc.in/
Kanoon https://www.kanoon.ir/
Toyokeizai https://toyokeizai.net/
Hindustantimes https://www.hindustantimes.com/
Dominos https://www.dominos.com/
Next https://www.next.co.uk/
Net https://net.hr/
Keiba https://keiba.go.jp/
Iha https://www.iha.ee/
Emojipedia https://emojipedia.org/
Gulfnews https://gulfnews.com/
Climatempo https://www.climatempo.com.br/
Ekitan https://ekitan.com/
Joom https://www.joom.com/
Yesstyle https://www.yesstyle.com/
Ole https://www.ole.com.ar/
Berliner Zeitung https://www.berliner-zeitung.de/
Celsius https://www.celsius.com/
Clear Guide https://clear-guide.org/
Itv https://www.itv.com/
Hvg https://hvg.hu/
Cinemark https://www.cinemark.com/
Uline https://www.uline.com/
Drogasil https://www.drogasil.com.br/
Ardentnews https://www.ardentnews.co.kr/
Fussball https://www.fussball.de/
Puntoticket https://www.puntoticket.com/
Motogp https://www.motogp.com/
Reshak https://reshak.ru/
Kariyer https://www.kariyer.net/
Filmaffinity https://filmaffinity.com/
Uptune https://uptune.ir/
Gelderlander https://www.gelderlander.nl/
Infoseek https://www.infoseek.co.jp/
Wikicv https://wikicv.org/
Bancsabadell https://www.bancsabadell.com/
Magerta https://magerta.ir/
Netshoes https://www.netshoes.com.br/
Estadao https://www.estadao.com.br/
Telcel https://www.telcel.com/
Rozetka https://rozetka.com.ua/
Atptour https://www.atptour.com/
Niji Gazo https://niji-gazo.com/
Delishkitchen https://delishkitchen.tv/
Sky https://www.sky.com/
Buchstaben https://www.buchstaben.com/
Metropoles https://www.metropoles.com/
Vesselfinder https://www.vesselfinder.com/
Forbes https://www.forbes.com/
Mondialrelay https://www.mondialrelay.fr/
Famousbirthdays https://www.famousbirthdays.com/
Smule https://www.smule.com/
Jiosaavn https://www.jiosaavn.com/
Wellsfargo https://www.wellsfargo.com/
Sams https://www.sams.com.mx/
Vlxx https://vlxx.app/
Feverup https://feverup.com/
Hyundai https://www.hyundai.com/
24ur https://www.24ur.com/
Colaboraread https://www.colaboraread.com.br/
Thesimsresource https://www.thesimsresource.com/
Zougla https://www.zougla.gr/
Myanimelist https://myanimelist.net/
Anandabazar https://www.anandabazar.com/
Aniwaves https://aniwaves.ru/
Ceneo https://www.ceneo.pl/
Bluedart https://www.bluedart.com/
Sanspo https://www.sanspo.com/
Reuters https://www.reuters.com/
Yodobashi https://www.yodobashi.com/
Tacobell https://www.tacobell.com/
Poder360 https://www.poder360.com.br/
Obramat https://www.obramat.es/
Nflshop https://www.nflshop.com/
Kwai https://www.kwai.com/
Haberturk https://www.haberturk.com/
Hindutamil https://www.hindutamil.in/
Mcdvoice https://www.mcdvoice.com/
Bash https://bash.com/
Americanexpress https://www.americanexpress.com/
Firstcry https://www.firstcry.com/
Gofundme https://www.gofundme.com/
Huggingface https://huggingface.co/
Azbyka https://azbyka.ru/
Danas https://www.danas.rs/
Rumble https://rumble.com/
Noticiasaominuto https://www.noticiasaominuto.com/
Dinamalar https://www.dinamalar.com/
Dunelm https://www.dunelm.com/
Ingresso https://www.ingresso.com/
Elevenlabs https://elevenlabs.io/
Sonyliv https://www.sonyliv.com/
Onlinehomeshop https://www.onlinehomeshop.com/
Lne https://www.lne.es/
Radios https://www.radios.com.br/
Discoverpilgrim https://discoverpilgrim.com/
Pagesjaunes https://www.pagesjaunes.fr/
Appsheet https://www.appsheet.com/
Esdnevnik https://esdnevnik.rs/
Taw Bio https://taw-bio.ir/
Tuoitre https://tuoitre.vn/
Marketwatch https://www.marketwatch.com/
Sangtacviet https://sangtacviet.app/
Boozt https://www.boozt.com/
Lanouvellerepublique https://www.lanouvellerepublique.fr/
Ikman https://ikman.lk/
Dtdc https://www.dtdc.com/
Hornbach https://www.hornbach.de/
Meteofrance https://meteofrance.com/
Theweathernetwork https://www.theweathernetwork.com/
Mangalib https://mangalib.me/
Stuff https://www.stuff.co.nz/
Gst https://www.gst.gov.in/
Goindigo https://www.goindigo.in/
Mlb https://www.mlb.com/
Pracuj https://www.pracuj.pl/
Sii https://www.sii.cl/
Sportinglife https://www.sportinglife.com/
Sport Fm https://www.sport-fm.gr/
Garnstudio https://www.garnstudio.com/
Perplexity https://www.perplexity.ai/
Pgportal https://pgportal.gov.in/
Cvs https://www.cvs.com/
Cwa https://www.cwa.gov.tw/
Sarkariresult https://www.sarkariresult.com/
But https://www.but.fr/
Eksisozluk https://eksisozluk.com/
Tractorsupply https://www.tractorsupply.com/
Bergfex https://www.bergfex.at/
Nbcsports https://www.nbcsports.com/
Tandfonline https://www.tandfonline.com/
Imgur https://imgur.com/
Clashofclans Layouts https://clashofclans-layouts.com/
Samsclub https://www.samsclub.com/
Russianfood https://www.russianfood.com/
Yaplakal https://www.yaplakal.com/
Dtek Dnem https://www.dtek-dnem.com.ua/
Reclameaqui https://www.reclameaqui.com.br/
Kniga Online https://kniga-online.com/
Tanishq https://www.tanishq.co.in/
Irna https://www.irna.ir/
Ireps https://www.ireps.gov.in/
Tradeinn https://www.tradeinn.com/
Vrbo https://www.vrbo.com/
Kmart https://www.kmart.co.nz/
Windguru https://www.windguru.cz/
Nefisyemektarifleri https://www.nefisyemektarifleri.com/
Darty https://www.darty.com/
Deavita https://deavita.com/
Ensonhaber https://www.ensonhaber.com/
Vertbaudet https://www.vertbaudet.fr/
Oantagonista https://oantagonista.com.br/
Chunichi https://www.chunichi.co.jp/
Elster https://www.elster.de/
Stihi https://stihi.ru/
Rewe https://www.rewe.de/
Sketchfab https://sketchfab.com/
Cnews https://www.cnews.fr/
Vrt https://www.vrt.be/
Vseinstrumenti https://www.vseinstrumenti.ru/
Currys https://www.currys.co.uk/
Dnevnik https://dnevnik.ru/
Nobat https://nobat.ir/
Tippmix https://www.tippmix.hu/
Tv9telugu https://tv9telugu.com/
Unian https://www.unian.ua/
Di https://www.di.se/
Sorrisi https://www.sorrisi.com/
Irs https://www.irs.gov/
Sicredi https://www.sicredi.com.br/
Deccanherald https://www.deccanherald.com/
Sportsplus https://sportsplus.ph/
Kathimerini https://www.kathimerini.gr/
Gtabase https://www.gtabase.com/
Torrid https://www.torrid.com/
Monopolygo https://www.monopolygo.com/
Sweetwater https://www.sweetwater.com/
Freejobalert https://www.freejobalert.com/
Openart https://openart.ai/
Ssa https://www.ssa.gov/
Hotstar https://www.hotstar.com/
Prehrajto https://prehrajto.cz/
Eronity https://www.eronity.com/
Novelphoenix https://novelphoenix.com/
V6velugu https://www.v6velugu.com/
Ambito https://www.ambito.com/
Wordreference https://www.wordreference.com/
Obilet https://www.obilet.com/
Abcnews https://abcnews.com/
Pexels https://www.pexels.com/
Cultura https://www.cultura.com/
Casa https://www.casa.it/
Lindependant https://www.lindependant.fr/
Soccer365 https://soccer365.ru/
Ebird https://ebird.org/
Bunnings https://www.bunnings.com.au/
Emochi https://emochi.com/
Aloyoga https://www.aloyoga.com/
Alexishawkey https://alexishawkey.com/
Alexisopsidian https://alexisopsidian.com/
Coach https://www.coach.com/
Coca Cola https://www.coca-cola.com/
Rip https://rip.ie/
Doctoreto https://doctoreto.com/
Hankyung https://www.hankyung.com/
Manualslib https://www.manualslib.com/
Partslink24 https://www.partslink24.com/
Egramswaraj https://egramswaraj.gov.in/
Carvana https://www.carvana.com/
Hepsiburada https://www.hepsiburada.com/
Hibiny https://www.hibiny.ru/
Research Panel https://research-panel.jp/
888scoreonline https://www.888scoreonline.net/
Meesho https://www.meesho.com/
Seasonvar https://seasonvar.ru/
Playerok https://playerok.com/
Conforama https://www.conforama.fr/
Shopino https://shopino.app/
Croma https://www.croma.com/
Masteredu https://masteredu.ai/
Money https://www.money.pl/
Ticketone https://www.ticketone.it/
Elcorreo https://www.elcorreo.com/
Akakce https://www.akakce.com/
Mixnews https://mixnews.lv/
Bakecaincontrii https://www.bakecaincontrii.com/
Royalroad https://www.royalroad.com/
Libertaddigital https://www.libertaddigital.com/
Europapress https://www.europapress.es/
Lefties https://www.lefties.com/
Romeo https://www.romeo.com/
Av Th https://av-th.io/
Kompas https://www.kompas.com/
Shopch https://www.shopch.jp/
Tv Asahi https://www.tv-asahi.co.jp/
Sponichi https://www.sponichi.co.jp/
Coursera https://www.coursera.org/
Goldfishouncereburial https://goldfishouncereburial.com/
Priceoye https://priceoye.pk/
Yapigames https://www.yapigames.com/
Joyn https://www.joyn.de/
Thriftbooks https://www.thriftbooks.com/
Coinmastergame https://support.coinmastergame.com/
Boulanger https://www.boulanger.com/
Go Manga https://www.go-manga.com/
Gmx https://www.gmx.net/
Diy https://www.diy.com/
Telecinco https://www.telecinco.es/
Telegraph https://www.telegraph.co.uk/
Fakt https://www.fakt.pl/
Search Sprint https://search-sprint.com/
Navima https://www.navima.jp/
Iranjib https://www.iranjib.ir/
Nnppffccddggdd https://nnppffccddggdd.com/
Xnxtt https://xnxtt.com/
Supersport https://supersport.hr/
Djatoya https://djatoya.com/
Tombola https://www.tombola.it/
Iddaa https://www.iddaa.com/
Meshok https://meshok.net/
Loveread https://loveread.ec/
Thalia https://www.thalia.de/
Virgilio https://www.virgilio.it/
Dns Shop https://www.dns-shop.ru/
Michaelkors https://www.michaelkors.com/
Bhaskar https://www.bhaskar.com/
Mdr https://www.mdr.de/
Workupjob https://workupjob.com/
Jigsawplanet https://www.jigsawplanet.com/
Dsssbonline https://dsssbonline.nic.in/
Secop https://www.secop.gov.co/
Abv https://abv.bg/
Science Et Vie https://www.science-et-vie.com/
Snai https://www.snai.it/
Ulta https://www.ulta.com/
Huffpost https://www.huffpost.com/
Affirm https://www.affirm.com/
Myfigurecollection https://myfigurecollection.net/
Nature https://www.nature.com/
Nitrotype https://www.nitrotype.com/
Swarovski https://www.swarovski.com/
Sueddeutsche https://www.sueddeutsche.de/
List https://www.list.am/
Blesk https://www.blesk.cz/
Gsp https://www.gsp.ro/
Airtel https://www.airtel.in/
Teenxy https://teenxy.com/
Nos https://nos.nl/
Housing https://housing.com/
Iefimerida https://www.iefimerida.gr/
Ndmais https://ndmais.com.br/
Newsbeast https://www.newsbeast.gr/
Railyatri https://www.railyatri.in/
Asclepiuswellness https://www.asclepiuswellness.com/
Buffermotivatorsuffice https://buffermotivatorsuffice.com/
Nintendo https://www.nintendo.com/
Tori https://www.tori.fi/
Ondisk https://ondisk.co.kr/
Navi https://navi.com/
Linternaute https://www.linternaute.com/
Meteofor https://meteofor.lt/
Todorelatos https://www.todorelatos.com/
Musinsa https://www.musinsa.com/
Mynimeku https://www.mynimeku.com/
"""

def _parse_official(text):
    """Lines are `name address`; the name may have several words (`Stack Overflow https://stackoverflow.com/`)."""
    out = {}
    for line in text.split("\n"):
        parts = line.split()
        if len(parts) < 2:
            continue
        address = re.sub(r"^https?://", "", parts[-1]).rstrip("/")
        name = "".join(parts[:-1]).lower()
        out.setdefault(name, address)
    return out


OFFICIAL = _parse_official(OFFICIAL_SITES)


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
