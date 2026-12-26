import os
import re
import csv
import gzip
import html
import hashlib
import json
import math
import time
import sqlite3
import threading
import feedparser
import requests
import random
import shutil
from collections import Counter, defaultdict
from urllib.parse import urljoin, urlparse, urlunparse
from xml.sax.saxutils import escape as xml_escape
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime, parsedate_to_datetime

# --- KONFIGURASI PATH, TIMEZONE & DOMAIN OTOMATIS ---
DB_PATH = "database.sqlite"
RSS_FILE = "rss_list.txt"
KEYWORDS_FILE = "keywords.txt"
OUTPUT_DIR = "."
ARTIKEL_DIR = "artikel"
ITEMS_PER_PAGE = 200
MAX_DB_ARTICLES = 10000
DEFAULT_BATCH_SIZE = int(os.environ.get("BATCH_SIZE", "500"))
MAX_RUNTIME_MINUTES = int(os.environ.get("MAX_RUNTIME_MINUTES", "320"))
SCRAPE_RESERVE_MINUTES = int(os.environ.get("SCRAPE_RESERVE_MINUTES", "20"))

# Timezone lokal (default WIB = UTC+7) & tanpa filter waktu
LOCAL_TZ_OFFSET_HOURS = int(os.environ.get("TZ_OFFSET_HOURS", "7"))
LOCAL_TZ = timezone(timedelta(hours=LOCAL_TZ_OFFSET_HOURS))
ONLY_TODAY = os.environ.get("ONLY_TODAY", "0").strip() == "1"        # diubah dari "1" ke "0"
MIN_PUBLISH_DATE = os.environ.get("MIN_PUBLISH_DATE", "").strip()     # biarkan kosong
MAX_ARTICLE_AGE_HOURS = float(os.environ.get("MAX_ARTICLE_AGE_HOURS", "0"))  # diubah dari "1" ke "0"
DB_RETENTION_HOURS = float(os.environ.get("DB_RETENTION_HOURS", "0"))        # diubah dari "24" ke "0"
NEWS_SITEMAP_HOURS = float(os.environ.get("NEWS_SITEMAP_HOURS", "48"))       # diubah dari "1" ke "48"
DEFAULT_PLACEHOLDER_IMG = "https://via.placeholder.com/350x180/2563eb/ffffff?text=Global+News+Desk"

DB_LOCK = threading.Lock()

SITE_URL = os.environ.get("SITE_URL", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("FIREBASE_PROJECT_ID", "").strip()
GH_REPO = os.environ.get("GITHUB_REPOSITORY", "")
GL_PROJECT_URL = os.environ.get("CI_PROJECT_URL", "")
GL_PAGES_URL = os.environ.get("CI_PAGES_URL", "")
GL_NS = os.environ.get("CI_PROJECT_NAMESPACE", "")
GL_PROJ = os.environ.get("CI_PROJECT_NAME", "")

if SITE_URL:
    BASE_URL = SITE_URL.rstrip("/")
elif FIREBASE_PROJECT_ID:
    BASE_URL = f"https://{FIREBASE_PROJECT_ID}.web.app"
elif "/" in GH_REPO:
    gh_owner, gh_name = GH_REPO.split("/", 1)
    if gh_name.lower() == f"{gh_owner.lower()}.github.io":
        BASE_URL = f"https://{gh_name.lower()}"
    else:
        BASE_URL = f"https://{gh_owner.lower()}.github.io/{gh_name}"
elif GL_PAGES_URL:
    BASE_URL = GL_PAGES_URL.rstrip("/")
elif GL_NS and GL_PROJ:
    BASE_URL = f"https://{GL_NS.lower()}.gitlab.io/{GL_PROJ}"
else:
    BASE_URL = "https://artikelsemua45.web.app"

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36'
}

EN_SYNONYMS = {
    r'\bannounced\b': ['unveiled', 'revealed', 'declared', 'confirmed'],
    r'\bannounces\b': ['unveils', 'reveals', 'introduces', 'confirms'],
    r'\bsaid\b': ['stated', 'noted', 'remarked', 'mentioned'],
    r'\bsays\b': ['states', 'notes', 'indicates', 'claims'],
    r'\bnew\b': ['latest', 'upcoming', 'newly introduced', 'fresh'],
    r'\bbig\b': ['major', 'significant', 'massive', 'substantial'],
    r'\bissue\b': ['problem', 'concern', 'glitch', 'matter'],
    r'\bissues\b': ['problems', 'concerns', 'complications', 'challenges'],
    r'\busers\b': ['customers', 'consumers', 'owners', 'people'],
    r'\bcompany\b': ['firm', 'tech giant', 'organization', 'manufacturer'],
    r'\blaunched\b': ['rolled out', 'introduced', 'released', 'debuted'],
    r'\blaunches\b': ['rolls out', 'introduces', 'releases', 'debuts'],
    r'\bplan\b': ['strategy', 'initiative', 'proposal', 'blueprint'],
    r'\bplans\b': ['aims', 'intends', 'prepares', 'looks'],
    r'\bshowed\b': ['demonstrated', 'indicated', 'highlighted', 'revealed'],
    r'\bshows\b': ['demonstrates', 'indicates', 'highlights', 'reveals'],
    r'\bupdate\b': ['upgrade', 'revision', 'enhancement', 'patch'],
    r'\bimportant\b': ['crucial', 'key', 'notable', 'vital'],
    r'\bquickly\b': ['rapidly', 'swiftly', 'promptly'],
    r'\bcurrently\b': ['presently', 'at the moment', 'right now']
}

CATEGORY_RULES = {
    "AI & Tech": ["ai", "openai", "claude", "gemini", "llm", "chatgpt", "robot", "software", "cloud", "google", "microsoft", "meta", "anthropic"],
    "Hardware & Chips": ["nvidia", "amd", "intel", "chip", "gpu", "cpu", "semiconductor", "tsmc", "processor", "laptop", "gaming"],
    "EV & Auto": ["ev", "electric", "tesla", "byd", "car", "suv", "vehicle", "battery", "autonomous", "waymo", "cybertruck", "motor"],
    "Gadgets": ["apple", "iphone", "android", "samsung", "pixel", "phone", "smartphone", "camera", "watch", "ipad", "macbook"],
    "Business & Policy": ["trump", "senate", "law", "investigation", "china", "tariff", "billion", "million", "ceo", "stock", "market", "sec", "trade"]
}

STOP_WORDS = {
    'the', 'and', 'for', 'with', 'that', 'this', 'from', 'its', 'are', 'was',
    'latest', 'update', 'report', 'news', 'breaking', 'new', 'how', 'why',
    'what', 'when', 'who', 'will', 'can', 'has', 'have', 'had', 'not', 'but',
    'out', 'about', 'into', 'over', 'after', 'more', 'your', 'you', 'all'
}

ENGLISH_DISTINCTIVE_STOPWORDS = {
    'the', 'and', 'of', 'to', 'is', 'that', 'for', 'with', 'are', 'was',
    'from', 'this', 'have', 'has', 'had', 'they', 'their', 'which', 'will',
    'would', 'been', 'were', 'said', 'about', 'into', 'could', 'than', 'other'
}

ADSTERRA_CODE = """
<div style="text-align:center; margin:20px 0;">
    <script type="text/javascript">
        atOptions = {
            'key' : 'f9e40eb3b3cd05f1038aac7b36b33ad2',
            'format' : 'iframe',
            'height' : 90,
            'width' : 728,
            'params' : {}
        };
    </script>
    <script type="text/javascript" src="https://upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"></script>
</div>
"""


# --- HELPER TIMEZONE & WAKTU KONSISTEN (UTC & LOKAL) ---

def now_utc():
    return datetime.now(timezone.utc)


def now_local():
    return datetime.now(LOCAL_TZ)


def parse_to_utc(raw_dt):
    """Parse ISO-8601, RFC-2822, atau struct_time feedparser ke datetime UTC-aware."""
    if raw_dt is None:
        return None
    if isinstance(raw_dt, datetime):
        return raw_dt.replace(tzinfo=timezone.utc) if raw_dt.tzinfo is None else raw_dt.astimezone(timezone.utc)
    if isinstance(raw_dt, time.struct_time) or (isinstance(raw_dt, tuple) and len(raw_dt) >= 6):
        try:
            return datetime(*raw_dt[:6], tzinfo=timezone.utc)
        except Exception:
            return None

    raw = str(raw_dt).strip()
    if not raw:
        return None

    for parser in (
        lambda s: datetime.fromisoformat(s.replace("Z", "+00:00")),
        parsedate_to_datetime,
    ):
        try:
            dt = parser(raw)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            else:
                dt = dt.astimezone(timezone.utc)
            return dt
        except Exception:
            pass

    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(raw[:19], fmt).replace(tzinfo=timezone.utc)
        except Exception:
            pass
    return None


def format_iso_local(dt_or_str=None):
    """Format datetime ke ISO-8601 dengan offset timezone lokal eksplisit (mis. +07:00)."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    if dt is None:
        dt = now_utc()
    return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")


def format_iso_utc_z(dt_or_str=None):
    """Format datetime ke ISO-8601 UTC berakhiran Z."""
    dt = parse_to_utc(dt_or_str) if dt_or_str is not None else now_utc()
    if dt is None:
        dt = now_utc()
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def format_relative_age(dt_or_str):
    """Menghasilkan label tanggal-jam lokal + usia relatif dalam bahasa Inggris."""
    dt = parse_to_utc(dt_or_str)
    if dt is None:
        return "-", "-", ""
    local_dt = dt.astimezone(LOCAL_TZ)
    diff_sec = max(0, int((now_utc() - dt).total_seconds()))
    if diff_sec < 60:
        rel = "Just now"
    elif diff_sec < 3600:
        mins = diff_sec // 60
        rel = f"{mins} min ago" if mins == 1 else f"{mins} mins ago"
    elif diff_sec < 86400:
        hrs = diff_sec // 3600
        rel = f"{hrs} hour ago" if hrs == 1 else f"{hrs} hours ago"
    else:
        days = diff_sec // 86400
        rel = f"{days} day ago" if days == 1 else f"{days} days ago"
    date_label = local_dt.strftime("%d %b %Y, %H:%M")
    return date_label, rel, local_dt.isoformat(timespec="seconds")


def create_slug(title, artikel_id):
    clean = re.sub(r'[^a-zA-Z0-9\s-]', '', str(title)).lower()
    slug = re.sub(r'[\s-]+', '-', clean).strip('-')
    if not slug:
        slug = "news-article"
    return f"{slug[:65]}-{artikel_id}.html"


def get_article_rel_url(title, artikel_id):
    return f"{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_article_abs_url(title, artikel_id):
    return f"{BASE_URL}/{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_category_filename(category_name):
    slug = re.sub(r'[^a-z0-9]+', '-', str(category_name).lower()).strip('-')
    return f"category-{slug or 'general'}.html"


def apply_synonym_spin(text):
    for pattern, replacements in EN_SYNONYMS.items():
        if re.search(pattern, text, flags=re.IGNORECASE):
            if random.random() < 0.6:
                rep = random.choice(replacements)

                def replace_match(match):
                    word = match.group(0)
                    if word.istitle():
                        return rep.capitalize()
                    elif word.isupper():
                        return rep.upper()
                    return rep

                text = re.sub(pattern, replace_match, text, count=1, flags=re.IGNORECASE)
    return text


def paraphrase_title(title):
    if not title or title in ('No Title', 'Untitled Article', 'Tanpa Judul'):
        return 'Untitled Article'
    spun_title = apply_synonym_spin(title.strip())
    prefixes = ["Latest Update: ", "Tech Report: ", "Industry News: ", "Breaking: "]
    if random.random() < 0.30 and not any(spun_title.startswith(p) for p in prefixes):
        spun_title = random.choice(prefixes) + spun_title
    return spun_title


def local_paraphrase(text_html):
    if not text_html:
        return text_html
    try:
        soup = BeautifulSoup(text_html, 'html.parser')
        paragraphs = soup.find_all('p')
        transition_phrases = [
            "According to recent reports, ",
            "Sources indicate that ",
            "In a recent development, ",
            "Industry observers note that ",
            "It has been revealed that ",
            "Recent findings suggest that "
        ]
        new_paragraphs = []
        for p in paragraphs:
            text = p.get_text().strip()
            if not text:
                continue
            text = apply_synonym_spin(text)
            sentences = [s.strip() for s in re.split(r'(?<=[.!?])\s+', text) if s.strip()]
            if sentences and len(sentences) > 1 and random.random() < 0.55:
                first_sent = sentences[0]
                if not first_sent.startswith(tuple(transition_phrases)):
                    if len(first_sent) > 1 and not first_sent[:2].isupper():
                        first_sent = first_sent[0].lower() + first_sent[1:]
                    sentences[0] = random.choice(transition_phrases) + first_sent
            modified_text = ' '.join(sentences)
            if not modified_text.endswith(('.', '!', '?')):
                modified_text += '.'
            new_paragraphs.append(f"<p>{modified_text}</p>")
        return "\n".join(new_paragraphs) if new_paragraphs else text_html
    except Exception:
        return text_html


def detect_category(title):
    title_lower = str(title).lower()
    for category, keywords in CATEGORY_RULES.items():
        if any(re.search(r'\b' + re.escape(kw) + r'\b', title_lower) for kw in keywords):
            return category
    return "General"


def detect_sentiment(title):
    title_lower = str(title).lower()
    positive_words = ['surge', 'jump', 'gain', 'growth', 'boost', 'success', 'win', 'positive', 'rise']
    warning_words = ['risk', 'threat', 'attack', 'crash', 'drop', 'warning', 'decline', 'vulnerability', 'lawsuit', 'issue']
    if any(w in title_lower for w in positive_words):
        return "📈 Bullish"
    elif any(w in title_lower for w in warning_words):
        return "⚠️ Warning"
    return "⚖️ Neutral"


def extract_source_domain(url):
    try:
        netloc = urlparse(str(url)).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        parts = netloc.split('.')
        if len(parts) >= 2:
            name = parts[-2]
            special_names = {
                'theverge': 'The Verge',
                'techcrunch': 'TechCrunch',
                'arstechnica': 'Ars Technica',
                'engadget': 'Engadget',
                'wired': 'WIRED',
                'cnbc': 'CNBC',
                'bbc': 'BBC News',
                'cnn': 'CNN',
                'nytimes': 'NY Times',
                'reuters': 'Reuters',
                'bloomberg': 'Bloomberg',
                'huggingface': 'Hugging Face',
                'spring': 'PsyBlog',
                'delish': 'Delish'
            }
            return special_names.get(name, name.capitalize())
        return netloc or "News Source"
    except Exception:
        return "News Source"


def calculate_read_time(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        for script in soup(["script", "style"]):
            script.decompose()
        plain = soup.get_text(" ", strip=True)
        words = plain.split()
        word_count = len(words)
        sentence_count = max(1, len(re.findall(r'[.!?]+', plain)))
        minutes = max(1, round(word_count / 200))
        return minutes, word_count, sentence_count
    except Exception:
        return 1, 150, 8


def get_depth_tier(word_count):
    if word_count < 150:
        return "⚡ Quick Read"
    elif word_count < 500:
        return "📖 Standard"
    return "📚 Deep Dive"


def generate_tldr(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        paragraphs = body_div.find_all('p') if body_div else soup.find_all('p')
        valid_sents = []
        for p in paragraphs:
            txt = p.get_text().strip()
            if len(txt) > 50 and "read original article" not in txt.lower():
                sents = [s.strip() for s in re.split(r'(?<=[.!?])\s+', txt) if len(s.strip()) > 35]
                if sents:
                    valid_sents.append(sents[0])
            if len(valid_sents) >= 3:
                break
        if len(valid_sents) < 2:
            return ""
        bullets = "".join([f"<li style='margin-bottom:6px;'>{s}</li>" for s in valid_sents[:3]])
        return f"""
        <div class="tldr-box" style="background: rgba(37, 99, 235, 0.08); border-left: 4px solid #2563eb; padding: 14px 18px; border-radius: 8px; margin: 18px 0;">
            <div style="font-weight: 700; margin-bottom: 8px; color: #2563eb; font-size: 14px;">💡 Key Takeaways</div>
            <ul style="margin: 0; padding-left: 18px; font-size: 14px; line-height: 1.6;">{bullets}</ul>
        </div>
        """
    except Exception:
        return ""


def generate_table_of_contents(html_content, artikel_id, is_standalone=False):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        if not body_div:
            return html_content
        paragraphs = [p for p in body_div.find_all('p') if "read original article" not in p.get_text().lower()]
        if len(paragraphs) < 5:
            return html_content

        mid_idx = len(paragraphs) // 2
        paragraphs[0]['id'] = f"sec-start-{artikel_id}"
        paragraphs[mid_idx]['id'] = f"sec-mid-{artikel_id}"
        paragraphs[-1]['id'] = f"sec-end-{artikel_id}"

        onclick_attr = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-start-{artikel_id}\')"'
        onclick_mid = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-mid-{artikel_id}\')"'
        onclick_end = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-end-{artikel_id}\')"'

        toc_html = f"""
        <div style="display:flex; flex-wrap:wrap; align-items:center; gap:8px; margin:12px 0 18px 0; padding:10px 14px; border:1px solid var(--border, #e2e8f0); border-radius:8px; font-size:13px;">
            <strong style="color:var(--text-muted, #64748b);">📑 Quick Jump:</strong>
            <a href="#sec-start-{artikel_id}" {onclick_attr} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">1. Overview</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-mid-{artikel_id}" {onclick_mid} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">2. Key Details</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-end-{artikel_id}" {onclick_end} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">3. Closing Notes</a>
        </div>
        """
        return toc_html + str(soup)
    except Exception:
        return html_content


def extract_trending_topics(chunk, top_n=10):
    word_counts = Counter()
    for row in chunk:
        words = re.findall(r'\b[A-Za-z]{4,}\b', str(row[1]))
        for w in words:
            wl = w.lower()
            if wl not in STOP_WORDS:
                word_counts[w.capitalize()] += 1
    top_words = [word for word, count in word_counts.most_common(top_n) if count >= 2]
    if not top_words:
        return ""
    tags_html = "".join([
        f'<button class="trend-tag" onclick="searchTopic(\'{w.lower()}\')">🔥 #{w}</button>'
        for w in top_words
    ])
    return f"""
    <div class="trending-bar">
        <span style="font-size:12px; font-weight:700; color:var(--text-muted); margin-right:4px;">POPULAR TAGS:</span>
        {tags_html}
    </div>
    """


def generate_breaking_ticker(chunk, limit=6):
    latest = chunk[:limit]
    if not latest:
        return ""
    links = "".join([
        f'<a class="ticker-item" href="{get_article_rel_url(row[1], row[0])}" style="text-decoration:none;">⚡ #{row[0]} {row[1]}</a>'
        for row in latest
    ])
    return f"""
    <div class="ticker-wrap">
        <div class="ticker-label">BREAKING</div>
        <div class="ticker-scroll">
            <div class="ticker-track">{links}{links}</div>
        </div>
    </div>
    """


def build_related_index(rows):
    """Bangun inverted index kata satu kali agar pencarian artikel terkait berjalan O(1) kandidat."""
    row_titles = {}
    row_words = {}
    inverted = defaultdict(list)
    for row in rows:
        r_id, r_judul = row[0], row[1]
        words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(r_judul).lower()) if w not in STOP_WORDS}
        row_titles[r_id] = r_judul
        row_words[r_id] = words
        for w in words:
            inverted[w].append(r_id)
    return row_titles, row_words, inverted


def get_related_articles_links(current_id, current_title, all_rows, limit=4, is_inside_subdir=True, related_index=None):
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index

    current_words = row_words.get(current_id)
    if current_words is None:
        current_words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(current_title).lower()) if w not in STOP_WORDS}

    overlap_counts = Counter()
    for w in current_words:
        for cand_id in inverted.get(w, ()):
            if cand_id != current_id:
                overlap_counts[cand_id] += 1

    if overlap_counts:
        top_ids = [
            cid for cid, _ in sorted(
                overlap_counts.items(),
                key=lambda x: (x[1], x[0]),
                reverse=True
            )[:limit]
        ]
    else:
        top_ids = [r[0] for r in all_rows if r[0] != current_id][:limit]

    if not top_ids:
        return ""

    items_html = ""
    for r_id in top_ids:
        r_judul = row_titles.get(r_id, "")
        slug_href = create_slug(r_judul, r_id) if is_inside_subdir else get_article_rel_url(r_judul, r_id)
        items_html += f"""
        <a href="{slug_href}" style="display:block; width:100%; box-sizing:border-box; text-align:left; text-decoration:none; background:transparent; border:1px solid var(--border, #e2e8f0); padding:10px 14px; border-radius:8px; margin-bottom:8px; color:var(--text-main, #1e293b); font-size:14px; font-weight:600; transition:0.2s;">
            📰 #{r_id}. {r_judul}
        </a>
        """
    return f"""
    <div style="margin-top: 28px; padding-top: 18px; border-top: 1px dashed var(--border, #e2e8f0);">
        <h3 style="font-size: 16px; margin: 0 0 12px 0; color: var(--text-main, #1e293b);">🔗 Related Articles</h3>
        {items_html}
    </div>
    """


def generate_news_schema(chunk, page_url, page_title="Global News Desk - Interactive News Portal (Latest Updates)"):
    now_iso = format_iso_local(now_local())
    latest_pub_iso = format_iso_local(chunk[0][4]) if chunk and chunk[0][4] else now_iso

    item_list = []
    for idx, item in enumerate(chunk[:20], 1):
        artikel_id, judul, _, gambar, tanggal_publish, tanggal_update, _ = item
        pub_iso = format_iso_local(tanggal_publish) if tanggal_publish else now_iso
        mod_iso = format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else now_iso
        entry = {
            "@type": "ListItem",
            "position": idx,
            "item": {
                "@type": "NewsArticle",
                "headline": judul[:110],
                "url": get_article_abs_url(judul, artikel_id),
                "datePublished": pub_iso,
                "dateModified": mod_iso,
                "inLanguage": "en",
                "author": {"@type": "Person", "name": "Global News Desk Editor"},
                "publisher": {
                    "@type": "NewsMediaOrganization",
                    "name": "Global News Desk",
                    "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
                },
                "image": validate_image_url(gambar)
            }
        }
        item_list.append(entry)

    collection_page_schema = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": page_title,
        "url": page_url,
        "datePublished": latest_pub_iso,
        "dateModified": now_iso,
        "inLanguage": "en",
        "isPartOf": {"@type": "WebSite", "url": f"{BASE_URL}/", "name": "Global News Desk"}
    }

    breadcrumb = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "Catalog", "item": page_url}
        ]
    }

    item_list_schema = {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "itemListElement": item_list
    }
    return (
        f'<script type="application/ld+json">{json.dumps(collection_page_schema, ensure_ascii=False)}</script>\n'
        f'<script type="application/ld+json">{json.dumps(item_list_schema, ensure_ascii=False)}</script>\n'
        f'<script type="application/ld+json">{json.dumps(breadcrumb, ensure_ascii=False)}</script>'
    )


def generate_json_api_export(rows):
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    api_data = []
    for row in rows:
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = row
        soup = BeautifulSoup(konten, 'html.parser')
        plain_text = soup.get_text(" ", strip=True)
        api_data.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_abs_url(judul, artikel_id),
            "source_link": link,
            "image": validate_image_url(gambar),
            "category": detect_category(judul),
            "sentiment": detect_sentiment(judul),
            "source": extract_source_domain(link),
            "published": format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local(),
            "updated": format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else format_iso_local(),
            "language": "en",
            "snippet": plain_text[:200]
        })
    with open(os.path.join(api_dir, "articles.json"), "w", encoding="utf-8") as f:
        json.dump(api_data, f, indent=2, ensure_ascii=False)


def generate_rss_feeds_per_category(rows):
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_rfc = format_datetime(now_local())

    latest_rows = rows[:30]
    items_xml = []
    for row in latest_rows:
        artikel_id, judul, konten, _, tanggal_publish, _, _ = row
        soup = BeautifulSoup(konten, 'html.parser')
        desc = soup.get_text(" ", strip=True)[:280]
        safe_title = xml_escape(judul)
        safe_desc = xml_escape(desc)
        item_url = xml_escape(get_article_abs_url(judul, artikel_id))
        pub_dt = (parse_to_utc(tanggal_publish) or now_utc()).astimezone(LOCAL_TZ)
        pub_rfc = format_datetime(pub_dt)
        items_xml.append(f"""
        <item>
            <title>{safe_title}</title>
            <link>{item_url}</link>
            <guid>{item_url}</guid>
            <pubDate>{pub_rfc}</pubDate>
            <description>{safe_desc}...</description>
        </item>""")

    main_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<?xml-stylesheet type="text/xsl" href="feed.xsl"?>
<rss version="2.0">
<channel>
    <title>Global News Desk - Latest English News Feed</title>
    <link>{BASE_URL}/</link>
    <description>Hourly curated English technology, automotive, and business news.</description>
    <language>en-us</language>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    <pubDate>{now_rfc}</pubDate>
    {''.join(items_xml)}
</channel>
</rss>"""
    main_rss = inject_websub_hub_into_rss(main_rss)
    with open(os.path.join(OUTPUT_DIR, "feed.xml"), "w", encoding="utf-8") as f:
        f.write(main_rss)

    for cat in CATEGORY_RULES.keys():
        cat_rows = [r for r in rows if detect_category(r[1]) == cat][:15]
        if not cat_rows:
            continue
        cat_items = []
        for row in cat_rows:
            artikel_id, judul, konten, _, tanggal_publish, _, _ = row
            soup = BeautifulSoup(konten, 'html.parser')
            desc = soup.get_text(" ", strip=True)[:280]
            safe_title = xml_escape(judul)
            safe_desc = xml_escape(desc)
            item_url = xml_escape(get_article_abs_url(judul, artikel_id))
            pub_dt = (parse_to_utc(tanggal_publish) or now_utc()).astimezone(LOCAL_TZ)
            pub_rfc = format_datetime(pub_dt)
            cat_items.append(f"""
            <item>
                <title>{safe_title}</title>
                <link>{item_url}</link>
                <guid>{item_url}</guid>
                <pubDate>{pub_rfc}</pubDate>
                <description>{safe_desc}...</description>
            </item>""")

        cat_filename = f"feed-{cat.lower().replace(' & ', '-').replace(' ', '-')}.xml"
        cat_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Global News Desk - {cat}</title>
    <link>{BASE_URL}/</link>
    <description>Curated English news feed for {cat}.</description>
    <language>en-us</language>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    <pubDate>{now_rfc}</pubDate>
    {''.join(cat_items)}
</channel>
</rss>"""
        with open(os.path.join(OUTPUT_DIR, cat_filename), "w", encoding="utf-8") as f:
            f.write(cat_rss)


def init_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("PRAGMA journal_mode=WAL;")
    cursor.execute("PRAGMA synchronous=NORMAL;")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS artikel (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            link TEXT UNIQUE,
            judul TEXT,
            konten TEXT,
            gambar TEXT,
            tanggal_publish TEXT,
            tanggal_update TEXT
        )
    """)
    cursor.execute(f"DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT {MAX_DB_ARTICLES})")
    conn.commit()

    cursor.execute("PRAGMA table_info(artikel)")
    columns = [col[1] for col in cursor.fetchall()]
    if 'gambar' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN gambar TEXT")
    if 'tanggal_publish' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_publish TEXT")
    if 'tanggal_update' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_update TEXT")
    conn.commit()
    conn.close()


def enforce_sqlite_size_limit(db_path=DB_PATH, max_mb=45):
    """Memastikan ukuran file SQLite tetap di bawah max_mb (default 45 MB) agar aman untuk git push GitHub."""
    if not os.path.exists(db_path):
        return 0
    max_bytes = int(max_mb) * 1024 * 1024
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")
        conn.execute("PRAGMA journal_mode=DELETE;")
        conn.execute("VACUUM;")
        conn.close()

        while os.path.exists(db_path) and os.path.getsize(db_path) > max_bytes:
            conn = sqlite3.connect(db_path, timeout=30)
            cur = conn.cursor()
            cur.execute("SELECT COUNT(*) FROM artikel")
            total = int(cur.fetchone()[0])
            if total <= 200:
                conn.close()
                break
            delete_count = max(100, total // 6)
            cur.execute(
                "DELETE FROM artikel WHERE id IN (SELECT id FROM artikel ORDER BY id ASC LIMIT ?)",
                (delete_count,),
            )
            conn.commit()
            conn.execute("VACUUM;")
            conn.close()
        return os.path.getsize(db_path) if os.path.exists(db_path) else 0
    except Exception:
        return 0


def export_backend_reports(total_baru, total_duplikat):
    try:
        backup_path = os.path.join(OUTPUT_DIR, "database_backup.sqlite")
        if os.path.exists(backup_path):
            os.remove(backup_path)

        db_bytes = enforce_sqlite_size_limit(DB_PATH, max_mb=45)

        report = {
            "lastBuild": format_iso_local(now_local()),
            "totalNewArticles": total_baru,
            "totalDuplicates": total_duplikat,
            "totalDatabaseArticles": count_database_articles(DB_PATH),
            "databaseSizeMB": round(db_bytes / (1024 * 1024), 2) if db_bytes else 0,
            "status": "Success"
        }
        with open(os.path.join(OUTPUT_DIR, "scrape_report.json"), "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)

        manifest = {
            "name": "Global News Desk - Interactive News Portal",
            "short_name": "GlobalNews",
            "start_url": "index.html",
            "display": "standalone",
            "background_color": "#0f172a",
            "theme_color": "#2563eb",
            "icons": [{"src": "favicon.ico", "sizes": "64x64 32x32 24x24 16x16", "type": "image/x-icon"}]
        }
        with open(os.path.join(OUTPUT_DIR, "manifest.json"), "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
    except Exception:
        pass


def fetch_feed_safely(feed_url, timeout=12):
    """Ambil RSS menggunakan requests+timeout agar server feed lambat tidak membuat worker hang."""
    try:
        resp = requests.get(feed_url, headers=HEADERS, timeout=timeout)
        if resp.status_code != 200 or not resp.content:
            return None
        return feedparser.parse(resp.content)
    except Exception:
        return None


def extract_publish_date_from_soup(soup):
    """Ekstrak tanggal & jam terbit akurat dari meta tag, JSON-LD, atau elemen <time>."""
    meta_props = [
        'article:published_time', 'og:published_time', 'article:modified_time',
        'og:updated_time', 'datePublished', 'publishdate', 'pubdate',
        'sailthru.date', 'DC.date.issued', 'date'
    ]
    for prop in meta_props:
        meta = (
            soup.find('meta', property=prop)
            or soup.find('meta', attrs={'name': prop})
            or soup.find('meta', attrs={'itemprop': prop})
        )
        if meta and meta.get('content'):
            val = meta['content'].strip()
            if parse_to_utc(val) is not None:
                return val

    for script in soup.find_all('script', type='application/ld+json'):
        try:
            raw_json = script.string or script.get_text()
            if not raw_json:
                continue
            data = json.loads(raw_json)
            stack = data if isinstance(data, list) else [data]
            for obj in stack:
                if not isinstance(obj, dict):
                    continue
                for key in ('datePublished', 'dateModified', 'dateCreated'):
                    if obj.get(key) and parse_to_utc(obj[key]) is not None:
                        return str(obj[key]).strip()
                graph = obj.get('@graph')
                if isinstance(graph, list):
                    for node in graph:
                        if isinstance(node, dict):
                            for key in ('datePublished', 'dateModified'):
                                if node.get(key) and parse_to_utc(node[key]) is not None:
                                    return str(node[key]).strip()
        except Exception:
            pass

    time_tag = soup.find('time', attrs={'datetime': True})
    if time_tag and time_tag.get('datetime'):
        val = time_tag['datetime'].strip()
        if parse_to_utc(val) is not None:
            return val
    return None


def extract_full_content(url):
    try:
        response = requests.get(url, headers=HEADERS, timeout=10)
        if response.status_code != 200:
            return None, None, None

        soup = BeautifulSoup(response.text, 'html.parser')

        image_url = None
        og_image = soup.find('meta', property='og:image') or soup.find('meta', attrs={'name': 'og:image'})
        if og_image and og_image.get('content'):
            image_url = og_image['content']
        image_url = validate_image_url(image_url)

        tanggal = extract_publish_date_from_soup(soup)

        for element in soup(["script", "style", "nav", "footer", "header", "aside"]):
            element.decompose()

        content_container = soup.find('article') or soup.find('div', class_=re.compile('content|post|article|body|entry', re.I))

        paragraphs = []
        if content_container:
            paragraphs = content_container.find_all(['p', 'h2', 'h3', 'li'])
        if not paragraphs:
            paragraphs = soup.find_all('p')

        full_text = []
        for p in paragraphs:
            text = p.get_text().strip()
            if len(text) > 30 and not any(x in text.lower() for x in ['cookie', 'privacy policy', 'subscribe', 'all rights reserved', 'terms of use', 'sign up', 'log in', 'copyright']):
                if p.name in ['h2', 'h3']:
                    full_text.append(f"<{p.name} style='margin-top:16px; margin-bottom:8px;'>{text}</{p.name}>")
                elif p.name == 'li':
                    full_text.append(f"<li>{text}</li>")
                else:
                    full_text.append(f"<p>{text}</p>")

        if not full_text:
            return None, image_url, tanggal

        resolved_html = resolve_relative_urls("\n".join(full_text), url)
        cleaned_html = sanitize_html_content(resolved_html)
        return cleaned_html, image_url, tanggal
    except Exception:
        return None, None, None


def load_keywords(file_path=KEYWORDS_FILE):
    """Memuat daftar keyword dari keywords.txt (satu keyword per baris) & compile regex cepat."""
    if not os.path.exists(file_path):
        return [], None
    seen = set()
    keywords = []
    with open(file_path, "r", encoding="utf-8-sig") as f:
        for line in f:
            kw = line.strip()
            if not kw or kw.startswith("#"):
                continue
            kl = kw.lower()
            if kl not in seen:
                seen.add(kl)
                keywords.append(kw)
    if not keywords:
        return [], None
    sorted_kws = sorted(keywords, key=lambda x: len(x), reverse=True)
    pattern = re.compile(r'\b(?:' + '|'.join(re.escape(k) for k in sorted_kws) + r')\b', re.IGNORECASE)
    kw_map = {k.lower(): k for k in keywords}
    return (keywords, (pattern, kw_map)), len(keywords)


def match_keyword(title, content_text, kw_bundle):
    """Mencocokkan artikel dengan 10.000+ keyword dalam sekali scan regex."""
    if not kw_bundle:
        return None
    pattern, kw_map = kw_bundle
    m = pattern.search(str(title or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    m = pattern.search(str(content_text or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    return None


def is_published_since(date_str=None, entry=None, min_date_str=MIN_PUBLISH_DATE, max_age_hours=MAX_ARTICLE_AGE_HOURS, require_date=False, only_today=ONLY_TODAY):
    """Memastikan artikel terbit dalam max_age_hours terakhir (default: 1 jam) dan hari ini (zona lokal)."""
    current_utc = now_utc()
    today_local = current_utc.astimezone(LOCAL_TZ).date()

    cutoff_utc = None
    if max_age_hours and max_age_hours > 0:
        cutoff_utc = current_utc - timedelta(hours=float(max_age_hours))
    elif min_date_str:
        try:
            cutoff_utc = datetime.fromisoformat(min_date_str[:10]).replace(tzinfo=LOCAL_TZ).astimezone(timezone.utc)
        except Exception:
            return True

    candidates = []
    if date_str:
        candidates.append(date_str)
    if entry is not None:
        for key in ("published_parsed", "updated_parsed"):
            if entry.get(key):
                candidates.append(entry.get(key))
        for key in ("published", "updated"):
            if entry.get(key):
                candidates.append(entry.get(key))

    parsed_dt = None
    for raw in candidates:
        dt = parse_to_utc(raw)
        if dt is not None:
            parsed_dt = dt
            break

    if parsed_dt is None:
        return False if require_date else True

    if parsed_dt > current_utc + timedelta(minutes=15):
        return False
    if cutoff_utc and parsed_dt < cutoff_utc:
        return False
    if only_today and parsed_dt.astimezone(LOCAL_TZ).date() != today_local:
        return False
    return True


def resolve_entry_publish_iso(date_str, entry):
    """Mengambil timestamp terbit yang tervalidasi dan mengubahnya ke ISO-8601 lokal ber-timezone."""
    candidates = [date_str]
    if entry is not None:
        candidates.extend([
            entry.get("published_parsed"),
            entry.get("updated_parsed"),
            entry.get("published"),
            entry.get("updated"),
        ])
    for raw in candidates:
        dt = parse_to_utc(raw)
        if dt is not None:
            return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")
    return format_iso_local(now_local())


def process_single_feed(feed_url, kw_bundle=None, shared_titles=None, shared_hashes=None, shared_links=None, scrape_deadline=None):
    feed_url = feed_url.strip()
    if not feed_url or feed_url.startswith("#"):
        return 0, 0
    baru = 0
    duplikat = 0
    try:
        feed = fetch_feed_safely(feed_url)
        if not feed or not getattr(feed, "entries", None):
            return 0, 0

        for entry in filter_recent_feed_entries(feed.entries, max_entries_per_feed=15):
            if scrape_deadline and time.monotonic() >= scrape_deadline:
                break
            raw_link = entry.get('link', '')
            link = strip_tracking_params(raw_link)
            raw_judul = normalize_article_title(entry.get('title', 'No Title'))
            if not link or not is_valid_http_url(link):
                continue

            if shared_links is not None:
                with DB_LOCK:
                    exists = link in shared_links
            else:
                with DB_LOCK:
                    conn = sqlite3.connect(DB_PATH, timeout=30)
                    cursor = conn.cursor()
                    cursor.execute("SELECT id FROM artikel WHERE link = ?", (link,))
                    exists = cursor.fetchone() is not None
                    conn.close()

            if exists:
                duplikat += 1
                continue

            if not is_published_since(None, entry, require_date=False):
                continue

            full_text_html, image_url, tanggal = extract_full_content(link)
            if not full_text_html:
                continue
            if not is_published_since(tanggal, entry, require_date=True):
                continue
            full_text_html = build_rss_entry_summary_fallback_guard(full_text_html)
            if (
                is_thin_content(full_text_html, min_words=350)
                or not has_minimum_paragraph_structure(full_text_html, min_paragraphs=4)
                or not filter_non_english_gibberish(full_text_html)
            ):
                continue
            image_url = validate_image_url(image_url)

            matched_kw = None
            if kw_bundle:
                plain_body_check = BeautifulSoup(full_text_html, 'html.parser').get_text(" ", strip=True)
                matched_kw = match_keyword(raw_judul, plain_body_check, kw_bundle)
                if not matched_kw:
                    continue

            judul = normalize_article_title(paraphrase_title(raw_judul))
            if matched_kw and matched_kw.lower() not in judul.lower():
                judul = normalize_article_title(f"{matched_kw.title()}: {judul}")

            content_hash = compute_content_hash(full_text_html)
            with DB_LOCK:
                if shared_hashes is not None and is_duplicate_content_hash(content_hash, shared_hashes):
                    duplikat += 1
                    continue
                if shared_titles is not None and is_duplicate_by_title_similarity(judul, shared_titles):
                    duplikat += 1
                    continue

            print(f"[*] Paraphrasing (EN) [KW: {matched_kw or 'ALL'}]: {judul[:45]}...")
            full_text_html = sanitize_html_content(local_paraphrase(full_text_html))

            tanggal_iso = resolve_entry_publish_iso(tanggal, entry)
            tanggal_update = format_iso_local(now_local())
            img_tag = f'<div style="text-align:center; margin-bottom:20px;"><img src="{image_url}" alt="{escape_html_text(judul)}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy"></div>' if image_url else ""
            konten_lengkap = f"""
            {img_tag}
            {ADSTERRA_CODE}
            <div class="article-body" style="line-height: 1.8;">
                {full_text_html}
                <p style="margin-top: 25px;">
                    <a href="{link}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                        &rarr; Read original article
                    </a>
                </p>
            </div>
            {ADSTERRA_CODE}
            """
            with DB_LOCK:
                conn = sqlite3.connect(DB_PATH, timeout=30)
                cursor = conn.cursor()
                try:
                    cursor.execute(
                        "INSERT INTO artikel (link, judul, konten, gambar, tanggal_publish, tanggal_update) VALUES (?, ?, ?, ?, ?, ?)",
                        (link, judul, konten_lengkap, image_url, tanggal_iso, tanggal_update)
                    )
                    conn.commit()
                    baru += 1
                    if shared_links is not None:
                        shared_links.add(link)
                    if shared_titles is not None:
                        shared_titles.append(judul)
                    if shared_hashes is not None and content_hash:
                        shared_hashes.add(content_hash)
                except sqlite3.IntegrityError:
                    duplikat += 1
                except Exception:
                    pass
                finally:
                    conn.close()
    except Exception:
        pass
    return baru, duplikat


def generate_standalone_article_pages(rows, related_index=None):
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    os.makedirs(artikel_path_dir, exist_ok=True)
    generated_urls = []
    if related_index is None:
        related_index = build_related_index(rows)

    fresh_widget_html = generate_fresh_links_widget(rows, limit=12, is_inside_subdir=True)
    for idx_row, item in enumerate(rows):
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
        slug_filename = create_slug(judul, artikel_id)
        file_path = os.path.join(artikel_path_dir, slug_filename)
        abs_url = get_article_abs_url(judul, artikel_id)
        generated_urls.append(abs_url)

        safe_title = str(judul).replace('"', '&quot;')
        soup_desc = BeautifulSoup(konten, 'html.parser')
        clean_desc = re.sub(r'\s+', ' ', soup_desc.get_text(" ", strip=True))[:155].replace('"', '&quot;')
        meta_keywords_tag = generate_meta_keywords_tag(judul)
        img_thumb = validate_image_url(gambar)
        category = detect_category(judul)
        sentiment = detect_sentiment(judul)
        source_name = extract_source_domain(link)
        read_mins, word_count, sentence_count = calculate_read_time(konten)
        depth_tier = get_depth_tier(word_count)
        difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)
        tldr_box = generate_tldr(konten)
        konten_with_toc = generate_table_of_contents(konten, artikel_id, is_standalone=True)
        related_box = get_related_articles_links(
            artikel_id, judul, rows, limit=4, is_inside_subdir=True, related_index=related_index
        )
        prev_next_nav = build_prev_next_navigation_html(idx_row, rows, is_inside_subdir=True)

        pub_iso = format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local()
        mod_iso = format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else pub_iso
        tgl_pub_label, rel_age, pub_dt_attr = format_relative_age(pub_iso)
        rel_badge = f" ({rel_age})" if rel_age else ""

        article_schema = {
            "@context": "https://schema.org",
            "@type": "NewsArticle",
            "headline": judul[:110],
            "image": [img_thumb],
            "datePublished": pub_iso,
            "dateModified": mod_iso,
            "inLanguage": "en",
            "author": {"@type": "Person", "name": "Global News Desk Editor"},
            "publisher": {
                "@type": "NewsMediaOrganization",
                "name": "Global News Desk",
                "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
            },
            "mainEntityOfPage": {"@type": "WebPage", "@id": abs_url}
        }

        breadcrumb_schema_tag = generate_article_breadcrumb_jsonld(judul, category, abs_url)
        faq_schema_tag = generate_faq_schema_jsonld(judul, konten)
        entity_meta_tags = generate_entity_and_topic_meta_tags(category, pub_iso, mod_iso)
        konten_with_toc = strip_duplicate_h1_in_article_body(konten_with_toc)
        konten_with_toc = enforce_external_links_rel_attributes(konten_with_toc)
        konten_with_toc = add_descriptive_image_alt_fallback(konten_with_toc, judul)
        konten_with_toc = add_structured_table_wrapper_and_lazy_iframes(konten_with_toc)
        konten_with_toc = ensure_img_explicit_aspect_ratio_style(konten_with_toc)
        konten_with_toc = ensure_balanced_paragraph_lengths(konten_with_toc, max_chars=900)
        konten_with_toc = strip_boilerplate_social_prompts(konten_with_toc)
        konten_with_toc = add_table_caption_or_scope_attrs(konten_with_toc)
        konten_with_toc = ensure_clean_anchor_texts(konten_with_toc)
        konten_with_toc = build_contextual_internal_anchors(
            konten_with_toc, artikel_id, judul, rows, related_index=related_index, max_links=2
        )
        konten_with_toc = strip_excessive_ads_from_short_articles(konten_with_toc, word_count, min_words_for_two_ads=500)
        speakable_schema_tag = generate_speakable_schema_jsonld(judul, abs_url)
        reading_meta_tags = generate_reading_time_meta_tags(read_mins, "Global News Desk Editor")
        author_schema_tag = generate_author_person_jsonld("Global News Desk Editor")
        breadcrumb_bar_html = generate_breadcrumb_html_bar(category, judul, is_inside_subdir=True)
        attribution_box_html = generate_editorial_attribution_box(source_name, link, pub_iso)
        freshness_badge_html = generate_live_update_freshness_badge(pub_iso)
        cat_pills_html = inject_related_category_pills(category, list(CATEGORY_RULES.keys()), is_inside_subdir=True)

        html_single = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <meta name="description" content="{clean_desc}">
    {meta_keywords_tag}
    <link rel="canonical" href="{abs_url}">
    <meta property="og:locale" content="en_US">
    <meta property="og:title" content="{safe_title}">
    <meta property="og:description" content="{clean_desc}">
    <meta property="og:image" content="{img_thumb}">
    <meta property="og:url" content="{abs_url}">
    <meta property="og:type" content="article">
    <meta property="og:updated_time" content="{mod_iso}">
    <meta name="pubdate" content="{pub_iso}">
    <script type="application/ld+json">{json.dumps(article_schema, ensure_ascii=False)}</script>
    {breadcrumb_schema_tag}
    {faq_schema_tag}
    {speakable_schema_tag}
    {author_schema_tag}
    {entity_meta_tags}
    {reading_meta_tags}
    <style>
        :root {{
            --primary: #2563eb;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body {{
            font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            line-height: 1.8;
        }}
        .article-wrapper {{
            max-width: 840px;
            margin: 0 auto;
            background: var(--card-bg);
            padding: 32px;
            border-radius: 12px;
            box-shadow: 0 4px 12px rgba(0,0,0,0.06);
        }}
        .top-nav {{
            display: flex;
            justify-content: space-between;
            align-items: center;
            padding-bottom: 16px;
            margin-bottom: 20px;
            border-bottom: 1px solid var(--border);
            flex-wrap: wrap;
            gap: 10px;
        }}
        .back-link {{
            text-decoration: none;
            color: var(--primary);
            font-weight: 700;
            font-size: 14px;
        }}
        .cat-badge {{
            background: var(--badge-bg);
            color: var(--badge-text);
            font-size: 12px;
            font-weight: 700;
            padding: 4px 10px;
            border-radius: 6px;
            text-decoration: none;
        }}
        h1 {{
            font-size: 28px;
            line-height: 1.35;
            margin: 10px 0 14px 0;
        }}
        .meta-line {{
            font-size: 13px;
            color: var(--text-muted);
            margin-bottom: 20px;
        }}
        .ctrl-btn {{
            background: var(--bg-color);
            color: var(--text-main);
            border: 1px solid var(--border);
            padding: 6px 12px;
            border-radius: 8px;
            cursor: pointer;
            font-size: 12px;
            font-weight: 600;
        }}
        @media (max-width: 600px) {{
            body {{ padding: 0; }}
            .article-wrapper {{ border-radius: 0; padding: 20px; }}
            h1 {{ font-size: 22px; }}
        }}
    </style>
</head>
<body>
    <div class="article-wrapper">
        <div class="top-nav">
            <a href="../index.html" class="back-link">&larr; Back to Portal Home</a>
            <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                <a href="../{get_category_filename(category)}" class="cat-badge">{category}</a>
                <span class="cat-badge" style="background:#fef3c7; color:#d97706;">{sentiment}</span>
                <button class="ctrl-btn" onclick="document.body.classList.toggle('dark-mode')">🌙 Dark Mode</button>
            </div>
        </div>
        <h1>{judul}</h1>
        {breadcrumb_bar_html}
        <div class="meta-line">🌐 Source: <strong>{source_name}</strong> &bull; 📅 <time datetime="{pub_dt_attr or pub_iso}">{tgl_pub_label}{rel_badge}</time> {freshness_badge_html} &bull; ⏱️ {read_mins} min read ({word_count} words, {depth_tier}, {difficulty_badge})</div>
        <div style="display:flex; gap:8px; flex-wrap:wrap; margin-bottom:18px;">
            <a href="https://api.whatsapp.com/send?text={safe_title}%20{abs_url}" target="_blank" rel="noopener" style="background:#25d366; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">💬 WhatsApp</a>
            <a href="https://twitter.com/intent/tweet?text={safe_title}&url={abs_url}" target="_blank" rel="noopener" style="background:#0f172a; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">✖ Share on X</a>
            <button class="ctrl-btn" onclick="navigator.clipboard.writeText(window.location.href).then(() => {{ this.innerText='✅ Copied!'; setTimeout(() => this.innerText='🔗 Copy Link', 1800); }})">🔗 Copy Link</button>
        </div>
        {tldr_box}
        {konten_with_toc}
        {attribution_box_html}
        {cat_pills_html}
        {prev_next_nav}
        {related_box}
        {fresh_widget_html}
        <footer style="margin-top:28px; padding-top:16px; border-top:1px solid var(--border); font-size:13px; color:var(--text-muted); display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
            <span>&copy; Global News Desk</span>
            <span style="display:flex; gap:14px; flex-wrap:wrap;">
                <a href="../index.html" style="color:var(--primary); text-decoration:none;">Home</a>
                <a href="../about.html" style="color:var(--primary); text-decoration:none;">About</a>
                <a href="../editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
                <a href="../sitemap.html" style="color:var(--primary); text-decoration:none;">Sitemap</a>
                <a href="../feed.xml" style="color:var(--primary); text-decoration:none;">RSS</a>
            </span>
        </footer>
    </div>
    <script>
        (function() {{
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {{
                document.body.classList.add('dark-mode');
            }}
            const btn = document.querySelector('.top-nav .ctrl-btn');
            if (btn) {{
                btn.onclick = function() {{
                    document.body.classList.toggle('dark-mode');
                    localStorage.setItem('themeMode', document.body.classList.contains('dark-mode') ? 'dark' : 'light');
                }};
            }}
        }})();
    </script>
</body>
</html>"""
        html_single = ensure_seo_index_meta_tags(html_single, abs_url)
        html_single = apply_noindex_for_thin_pages(html_single, word_count, min_words=250)
        html_single = add_image_dimensions_and_decoding(html_single)
        html_single = inject_pre_connect_hints(html_single)
        html_single = generate_security_headers_meta(html_single)
        html_single = generate_social_meta_twitter_cards(html_single, safe_title, clean_desc, img_thumb)
        html_single = inject_hreflang_and_locale_links(html_single, abs_url)
        html_single = inject_feed_discovery_links(html_single, is_inside_subdir=True)
        html_single = inject_opengraph_site_and_image_tags(html_single, img_thumb, safe_title)
        html_single = inject_canonical_self_reference_check(html_single, abs_url)
        html_single = inject_theme_color_meta(html_single)
        html_single = inject_googlebot_news_meta(html_single, extract_seo_keywords(judul))
        html_single = add_fetchpriority_high_to_hero_image(html_single)
        html_single = ensure_html_lang_attribute(html_single, "en")
        html_single = add_skip_to_content_link(html_single)
        html_single = ensure_heading_hierarchy_order(html_single)
        html_single = validate_jsonld_blocks_in_html(html_single)
        html_single = deduplicate_jsonld_scripts(html_single)

        with open(file_path, "w", encoding="utf-8") as f:
            f.write(html_single)

    print(f"✅ Halaman Artikel Tunggal: {len(generated_urls)} file HTML dibuat di folder /{ARTIKEL_DIR}/")
    return generated_urls


def generate_category_pages(rows):
    """Membuat halaman arsip statis per kategori untuk meningkatkan SEO & navigasi."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        grouped[detect_category(row[1])].append(row)

    category_urls = []
    now_iso = format_iso_local(now_local())
    for category, cat_rows in grouped.items():
        filename = get_category_filename(category)
        filepath = os.path.join(OUTPUT_DIR, filename)
        category_urls.append(f"{BASE_URL}/{filename}")

        cards_html = []
        for item in cat_rows[:200]:
            artikel_id, judul, _, gambar, tanggal_publish, _, link = item
            rel_url = get_article_rel_url(judul, artikel_id)
            source_name = extract_source_domain(link)
            tgl_pub_label, rel_age, _ = format_relative_age(tanggal_publish)
            rel_badge = f" ({rel_age})" if rel_age else ""
            cards_html.append(f"""
            <article style="background:var(--card-bg); border:1px solid var(--border); border-radius:10px; padding:16px;">
                <div style="font-size:12px; color:var(--text-muted); margin-bottom:6px;">🌐 {source_name} &bull; 📅 {tgl_pub_label}{rel_badge}</div>
                <h2 style="margin:0; font-size:17px; line-height:1.4;"><a href="{rel_url}" style="color:var(--text-main); text-decoration:none;">#{artikel_id}. {judul}</a></h2>
            </article>""")

        html_cat = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{category} - Interactive News Portal</title>
    <meta name="description" content="Latest curated English news in {category} ({len(cat_rows)} articles).">
    <meta property="og:updated_time" content="{now_iso}">
    <link rel="canonical" href="{BASE_URL}/{filename}">
    <style>
        :root {{ --bg-color:#f8fafc; --card-bg:#ffffff; --text-main:#1e293b; --text-muted:#64748b; --border:#e2e8f0; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); margin:0; padding:24px; }}
        .wrap {{ max-width:1050px; margin:0 auto; }}
        .grid {{ display:grid; grid-template-columns:repeat(auto-fill, minmax(300px, 1fr)); gap:16px; margin-top:20px; }}
    </style>
</head>
<body>
    <div class="wrap">
        <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
        <h1 style="margin:12px 0 4px 0;">📂 {category}</h1>
        <p style="color:var(--text-muted); margin:0;">Showing up to 200 of {len(cat_rows)} articles in this category.</p>
        <div class="grid">{''.join(cards_html)}</div>
    </div>
</body>
</html>"""
        html_cat = apply_shared_page_theme_and_footer(html_cat)
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(html_cat)

    return category_urls


def generate_404_page():
    """Membuat halaman 404.html ramah pengguna untuk GitHub Pages."""
    filepath = os.path.join(OUTPUT_DIR, "404.html")
    html_404 = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>404 - Page Not Found | Global News Desk</title>
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#0f172a; color:#f1f5f9; display:flex; align-items:center; justify-content:center; min-height:100vh; margin:0; padding:20px; text-align:center; }}
        .box {{ max-width:460px; background:#1e293b; padding:36px; border-radius:14px; box-shadow:0 10px 25px rgba(0,0,0,0.3); }}
        a {{ display:inline-block; margin-top:18px; background:#2563eb; color:#fff; padding:10px 20px; border-radius:8px; text-decoration:none; font-weight:700; }}
    </style>
</head>
<body>
    <div class="box">
        <h1 style="margin:0 0 10px 0; font-size:44px;">404</h1>
        <p style="color:#94a3b8; line-height:1.6;">The article or page you are looking for may have moved or been archived.</p>
        <a href="{BASE_URL}/index.html">Back to Home</a>
    </div>
</body>
</html>"""
    with open(filepath, "w", encoding="utf-8") as f:
        f.write(html_404)
    return filepath


def sort_rows_by_newest_publish(rows):
    """Mengurutkan baris artikel berdasarkan waktu publish terbaru (UTC), lalu ID terbesar."""
    return sorted(
        rows,
        key=lambda r: (parse_to_utc(r[4]) or datetime.min.replace(tzinfo=timezone.utc), r[0]),
        reverse=True,
    )


def generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls=None):
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    articles = sort_rows_by_newest_publish(cursor.fetchall())
    conn.close()

    now_iso = format_iso_local(now_local())
    sitemap_path = os.path.join(OUTPUT_DIR, "sitemap.xml")
    xml_parts = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
        f'  <url><loc>{BASE_URL}/</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>1.0</priority></url>',
        f'  <url><loc>{BASE_URL}/index.html</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.9</priority></url>',
        f'  <url><loc>{BASE_URL}/today.html</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.9</priority></url>',
        f'  <url><loc>{BASE_URL}/archive.html</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>',
        f'  <url><loc>{BASE_URL}/feed.xml</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>'
    ]

    for p in range(2, total_pages + 1):
        xml_parts.append(
            f'  <url><loc>{BASE_URL}/page{p}.html</loc><lastmod>{now_iso}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    for cat_url in (category_urls or []):
        xml_parts.append(
            f'  <url><loc>{cat_url}</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>'
        )

    for art_url in single_article_urls:
        xml_parts.append(
            f'  <url><loc>{art_url}</loc><lastmod>{now_iso}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    xml_parts.append('</urlset>')

    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write("\n".join(xml_parts))

    robots_path = os.path.join(OUTPUT_DIR, "robots.txt")
    robots_content = build_robots_meta_and_ai_crawler_policy([
        f"{BASE_URL}/sitemapindex.xml",
        f"{BASE_URL}/sitemap.xml",
        f"{BASE_URL}/news-sitemap.xml",
        f"{BASE_URL}/image-sitemap.xml",
        f"{BASE_URL}/feed.xml",
        f"{BASE_URL}/atom.xml",
    ])
    with open(robots_path, "w", encoding="utf-8") as f:
        f.write(robots_content)

    generate_rss_feeds_per_category(articles)
    generate_json_feed(articles)
    generate_json_api_export(articles)
    build_search_index_json(articles)
    generate_humans_txt()
    write_cname_if_configured()
    export_backend_reports(total_baru, total_duplikat)
    total_urls = len(single_article_urls) + len(category_urls or []) + total_pages + 3
    print(f"✅ Sitemap XML diperbarui: Total {total_urls} URL siap diindeks GSC.")


def export_paginated_files():
    if not os.path.exists(DB_PATH):
        return 0, [], []

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    rows = sort_rows_by_newest_publish(cursor.fetchall())
    conn.close()

    if not rows:
        return 0, [], []

    related_index = build_related_index(rows)
    single_article_urls = generate_standalone_article_pages(rows, related_index=related_index)
    category_urls = generate_category_pages(rows)
    generate_archive_index_page(rows)
    generate_404_page()

    total_articles = len(rows)
    total_pages = max(1, math.ceil(total_articles / ITEMS_PER_PAGE))

    all_categories = ["All", "AI & Tech", "Hardware & Chips", "EV & Auto", "Gadgets", "Business & Policy", "General"]

    cat_counts = {"All": total_articles}
    for row in rows:
        c = detect_category(row[1])
        cat_counts[c] = cat_counts.get(c, 0) + 1

    now_dt_local = now_local()
    now_iso = format_iso_local(now_dt_local)
    now_display = now_dt_local.strftime("%d %b %Y, %H:%M")

    for page_idx in range(total_pages):
        page_num = page_idx + 1
        filename = "index.html" if page_num == 1 else f"page{page_num}.html"
        chunk = rows[page_idx * ITEMS_PER_PAGE : (page_idx + 1) * ITEMS_PER_PAGE]
        part_name = "Home Page (Latest Updates)" if page_num == 1 else f"Page {page_num} (News Archive)"
        next_page_file = f"page{page_num + 1}.html" if page_num < total_pages else "index.html"
        next_page_label = f"Page {page_num + 1}" if page_num < total_pages else "Home Page"

        output_file = os.path.join(OUTPUT_DIR, filename)
        page_url = f"{BASE_URL}/{filename}"
        sample_titles = ", ".join([row[1][:50] for row in chunk[:5]])
        meta_desc = f"Updated today ({now_display}): {sample_titles}. Hourly English breaking news & article catalog."[:160]
        latest_item_iso = format_iso_local(chunk[0][4]) if chunk and chunk[0][4] else now_iso

        schema_script = generate_news_schema(chunk, page_url, page_title=f"Global News Desk - {part_name}")
        if page_num == 1:
            schema_script += (
                "\n    " + generate_website_searchaction_jsonld()
                + "\n    " + generate_organization_jsonld()
                + "\n    " + generate_site_navigation_jsonld(all_categories[1:])
            )
        internal_boost_html = build_internal_link_graph_boost(rows, top_n=8) if page_num == 1 else ""
        ticker_html = generate_breaking_ticker(chunk, limit=6)
        trending_html = extract_trending_topics(chunk, top_n=10)

        cat_buttons_html = ""
        for cat in all_categories:
            active_cls = "active" if cat == "All" else ""
            cnt = cat_counts.get(cat, 0)
            cat_buttons_html += f'<button class="cat-btn {active_cls}" onclick="filterByCategory(\'{cat}\', this)">{cat} ({cnt})</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="savedTabBtn" onclick="filterByCategory(\'SAVED\', this)">🔖 Saved (<span id="savedCount">0</span>)</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="historyTabBtn" onclick="filterByCategory(\'HISTORY\', this)">🕒 History</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="popularTabBtn" onclick="filterByCategory(\'POPULAR\', this)">🔥 Popular</button>\n'

        pagination_links = []
        for p in range(1, total_pages + 1):
            p_file = "index.html" if p == 1 else f"page{p}.html"
            active_cls = "active" if p == page_num else ""
            pagination_links.append(f'<a href="{p_file}" class="{active_cls}">Page {p}</a>')

        html_parts = []
        html_parts.append(f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Interactive News Portal - {part_name}</title>
    <meta name="description" content="{escape_html_text(meta_desc)}">
    <meta property="og:locale" content="en_US">
    <meta property="og:type" content="website">
    <meta property="og:title" content="Interactive News Portal - {part_name}">
    <meta property="og:description" content="{escape_html_text(meta_desc)}">
    <meta property="og:url" content="{page_url}">
    <meta property="og:updated_time" content="{now_iso}">
    <meta property="article:published_time" content="{latest_item_iso}">
    <meta property="article:modified_time" content="{now_iso}">
    <meta name="pubdate" content="{latest_item_iso}">
    <meta name="lastmod" content="{now_iso}">
    <link rel="manifest" href="manifest.json">
    <link rel="alternate" type="application/rss+xml" title="RSS Feed" href="feed.xml">
    {schema_script}
    <script src="https://cdnjs.cloudflare.com/ajax/libs/html2pdf.js/0.10.1/html2pdf.bundle.min.js"></script>
    <script src="https://cdnjs.cloudflare.com/ajax/libs/qrcodejs/1.0.0/qrcode.min.js"></script>
    <style>
        :root {{
            --primary: #2563eb;
            --primary-dark: #1d4ed8;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
            --font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            --line-height: 1.8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body.sepia-mode {{
            --bg-color: #f4ecd8;
            --card-bg: #fdfbf7;
            --text-main: #5c4033;
            --text-muted: #8c6d62;
            --border: #e0d0b8;
            --badge-bg: #faebd7;
            --badge-text: #8b4513;
        }}
        body.oled-mode {{
            --bg-color: #000000;
            --card-bg: #121212;
            --text-main: #e0e0e0;
            --text-muted: #aaaaaa;
            --border: #222222;
            --badge-bg: #1f1f1f;
            --badge-text: #bb86fc;
        }}
        body.font-serif {{ --font-family: Georgia, Cambria, 'Times New Roman', Times, serif; }}
        body.font-mono {{ --font-family: Consolas, Monaco, monospace; }}
        body.spacing-relaxed .article-body {{ line-height: 2.2 !important; }}
        body.spacing-compact .article-body {{ line-height: 1.4 !important; }}

        mark {{ background-color: #fef08a; color: inherit; padding: 2px 4px; border-radius: 4px; }}
        body.dark-mode mark {{ background-color: #854d0e; color: #fef9c3; }}

        body.zen-mode .header-box, body.zen-mode .ticker-wrap, body.zen-mode .card-actions, body.zen-mode .pagination, body.zen-mode .close-modal {{
            display: none !important;
        }}
        body.zen-mode .modal-content {{
            max-width: 950px !important;
            font-size: 19px !important;
        }}
        body {{
            font-family: var(--font-family);
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            transition: background-color 0.25s, color 0.25s;
        }}
        .container {{ max-width: 1200px; margin: 0 auto; }}
        .ticker-wrap {{ display: flex; align-items: center; background: var(--card-bg); border: 1px solid var(--border); border-radius: 10px; overflow: hidden; margin-bottom: 18px; box-shadow: 0 2px 4px rgba(0,0,0,0.04); }}
        .ticker-label {{ background: #dc2626; color: #fff; font-weight: 800; font-size: 12px; padding: 10px 14px; letter-spacing: 0.6px; flex-shrink: 0; }}
        .ticker-scroll {{ overflow: hidden; white-space: nowrap; width: 100%; padding: 8px 0; }}
        .ticker-track {{ display: inline-block; animation: tickerMove 35s linear infinite; }}
        .ticker-track:hover {{ animation-play-state: paused; }}
        .ticker-item {{ display: inline-block; margin-right: 36px; font-size: 13px; font-weight: 600; color: var(--text-main); cursor: pointer; }}
        .ticker-item:hover {{ color: var(--primary); }}
        @keyframes tickerMove {{ 0% {{ transform: translateX(0); }} 100% {{ transform: translateX(-50%); }} }}
        .header-box {{ background: var(--card-bg); padding: 30px; border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.1); text-align: center; margin-bottom: 30px; position: relative; }}
        .top-controls {{ display: flex; justify-content: flex-end; gap: 8px; margin-bottom: 12px; flex-wrap: wrap; align-items: center; }}
        .ctrl-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 7px 12px; border-radius: 8px; cursor: pointer; font-size: 13px; font-weight: 600; }}
        .ctrl-btn:hover {{ border-color: var(--primary); }}
        .header-box h1 {{ margin: 0 0 8px 0; font-size: 28px; color: var(--text-main); }}
        .search-row {{ display: flex; gap: 10px; max-width: 650px; margin: 18px auto 0 auto; flex-wrap: wrap; align-items: center; }}
        .search-row input {{ flex: 1; min-width: 220px; padding: 12px 18px; border: 2px solid var(--border); border-radius: 8px; font-size: 15px; background: var(--bg-color); color: var(--text-main); outline: none; }}
        .search-row input:focus {{ border-color: var(--primary); }}
        .search-row select {{ padding: 12px 14px; border: 2px solid var(--border); border-radius: 8px; font-size: 14px; background: var(--bg-color); color: var(--text-main); font-weight: 600; cursor: pointer; }}
        .mic-btn {{ background: var(--primary); color: white; border: none; padding: 12px 16px; border-radius: 8px; cursor: pointer; font-weight: bold; }}
        .trending-bar {{ display: flex; flex-wrap: wrap; justify-content: center; align-items: center; gap: 6px; margin-top: 14px; }}
        .trend-tag {{ background: transparent; border: 1px dashed var(--border); color: var(--text-muted); padding: 4px 10px; border-radius: 14px; font-size: 12px; font-weight: 600; cursor: pointer; }}
        .trend-tag:hover {{ color: var(--primary); border-color: var(--primary); }}
        .category-bar {{ display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; margin-top: 16px; }}
        .cat-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 6px 14px; border-radius: 20px; font-size: 13px; font-weight: 600; cursor: pointer; transition: 0.2s; }}
        .cat-btn.active, .cat-btn:hover {{ background: var(--primary); color: #ffffff; border-color: var(--primary); }}
        .grid-container {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(350px, 1fr)); gap: 25px; margin-bottom: 40px; }}
        .article-card {{ background: var(--card-bg); border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.05); padding: 20px; display: flex; flex-direction: column; justify-content: space-between; transition: transform 0.2s, box-shadow 0.2s; position: relative; }}
        .article-card:hover {{ transform: translateY(-4px); box-shadow: 0 10px 15px -3px rgba(0,0,0,0.12); }}
        .article-card img {{ width: 100%; height: 180px; object-fit: cover; border-radius: 8px; margin-bottom: 12px; }}
        .badge-row {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 8px; gap: 6px; }}
        .cat-badge {{ display: inline-block; background: var(--badge-bg); color: var(--badge-text); font-size: 11px; font-weight: 700; padding: 4px 10px; border-radius: 6px; text-transform: uppercase; letter-spacing: 0.4px; cursor: pointer; }}
        .source-badge {{ font-size: 11px; font-weight: 700; color: var(--text-muted); background: var(--bg-color); border: 1px solid var(--border); padding: 3px 8px; border-radius: 6px; }}
        .article-card h2 {{ font-size: 18px; margin: 0 0 10px 0; color: var(--text-main); line-height: 1.4; }}
        .article-card h2 a {{ color: inherit; text-decoration: none; }}
        .article-card h2 a:hover {{ color: var(--primary); }}
        .article-meta {{ font-size: 13px; color: var(--text-muted); margin-bottom: 15px; }}
        .card-actions {{ display: flex; justify-content: space-between; align-items: center; gap: 6px; border-top: 1px solid var(--border); padding-top: 15px; margin-top: auto; flex-wrap: wrap; }}
        .btn {{ background-color: var(--primary); color: white; border: none; padding: 8px 11px; border-radius: 6px; cursor: pointer; font-size: 12px; font-weight: 600; text-decoration: none; transition: background 0.2s; }}
        .btn:hover {{ background-color: var(--primary-dark); }}
        .btn-save {{ background-color: #f59e0b; }}
        .btn-save.saved {{ background-color: #7c3aed; }}
        .btn-share {{ background-color: #10b981; }}
        .btn-pdf {{ background-color: #ef4444; }}
        .pagination {{ text-align: center; margin: 40px 0; display: flex; justify-content: center; flex-wrap: wrap; gap: 8px; }}
        .pagination a {{ display: inline-block; padding: 10px 18px; background: var(--card-bg); border-radius: 6px; text-decoration: none; color: var(--text-main); font-weight: bold; box-shadow: 0 2px 4px rgba(0,0,0,0.05); }}
        .pagination a.active {{ background: var(--primary); color: white; }}
        .modal {{ display: none; position: fixed; z-index: 1000; left: 0; top: 0; width: 100%; height: 100%; background-color: rgba(0,0,0,0.65); justify-content: center; align-items: center; padding: 20px; box-sizing: border-box; }}
        .modal-content {{ background: var(--card-bg); color: var(--text-main); width: 100%; max-width: 820px; max-height: 88vh; border-radius: 12px; padding: 0 30px 30px 30px; overflow-y: auto; position: relative; font-size: 16px; }}
        .modal-sticky-bar {{ position: sticky; top: 0; background: var(--card-bg); z-index: 20; padding: 12px 0 10px 0; border-bottom: 1px solid var(--border); margin-bottom: 16px; }}
        .progress-track {{ width: 100%; height: 4px; background: var(--border); border-radius: 4px; overflow: hidden; margin-bottom: 10px; }}
        .progress-fill {{ height: 100%; width: 0%; background: var(--primary); transition: width 0.1s; }}
        .modal-toolbar {{ display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px; }}
        .close-modal {{ font-size: 26px; font-weight: bold; cursor: pointer; color: var(--text-muted); line-height: 1; }}
        .social-share-bar {{ display: flex; gap: 8px; margin: 15px 0; flex-wrap: wrap; }}
        .share-pill {{ padding: 6px 12px; border-radius: 6px; font-size: 12px; font-weight: 700; color: #fff; text-decoration: none; cursor: pointer; border: none; }}
        .back-to-top {{ position: fixed; bottom: 24px; right: 24px; background: var(--primary); color: #fff; border: none; width: 44px; height: 44px; border-radius: 50%; font-size: 18px; font-weight: bold; cursor: pointer; box-shadow: 0 4px 12px rgba(0,0,0,0.2); display: none; z-index: 900; }}
        #floatingNotePopup {{ display: none; position: absolute; z-index: 1500; background: #1e293b; color: #fff; padding: 6px 12px; border-radius: 6px; font-size: 12px; cursor: pointer; box-shadow: 0 4px 6px rgba(0,0,0,0.2); }}
    </style>
</head>
<body>
    <div id="floatingNotePopup" onclick="quickSaveHighlightToNotes()">📝 Save to Notes</div>
    <div class="container">
        {ticker_html}
        <div class="header-box">
            <div class="top-controls">
                <span id="streakBadge" style="font-size:12px; font-weight:700; color:var(--primary); background:var(--badge-bg); padding:6px 10px; border-radius:8px;">🔥 Streak: 1 Day</span>
                <button class="ctrl-btn" onclick="openAnalyticsModal()">📊 Analytics</button>
                <button class="ctrl-btn" onclick="openRandomArticle()">🎲 Surprise Me</button>
                <button class="ctrl-btn" onclick="exportHistoryJSON()">💾 Export History</button>
                <input type="color" id="customColorPicker" title="Pick Custom Theme Color" onchange="applyCustomColor(this.value)" style="width:32px; height:32px; border:none; cursor:pointer; background:none; vertical-align:middle;">
                <a href="feed.xml" target="_blank" class="ctrl-btn" style="text-decoration:none;">📡 RSS</a>
                <button class="ctrl-btn" id="themeBtn" onclick="cycleThemeMode()">🌙 Theme</button>
            </div>
            <h1>Interactive News &amp; Article Catalog - {part_name}</h1>
            <p style="color:var(--text-muted); margin:0;">
                <time datetime="{now_iso}">Updated today: {now_display}</time> • Page {page_num} of {total_pages} • Total {total_articles} English articles available in the daily news directory.
            </p>
            <div class="search-row">
                <input type="text" id="searchInput" placeholder="Search title, keyword, or source:name..." onkeyup="filterArticles()">
                <button class="mic-btn" onclick="startVoiceSearch()" title="Search by voice">🎙️</button>
                <select id="sortOrder" onchange="sortArticles()">
                    <option value="newest">⬇️ Newest</option>
                    <option value="oldest">⬆️ Oldest</option>
                </select>
            </div>
            {trending_html}
            <div class="category-bar">
                {cat_buttons_html}
            </div>
            <div style="margin-top: 15px; display:flex; justify-content:center; gap:16px; flex-wrap:wrap;">
                <a href="today.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">⚡ Today's Hourly News</a>
                <a href="{next_page_file}" style="color: var(--primary); text-decoration: none; font-weight: bold;">📄 Switch to {next_page_label} →</a>
                <a href="sitemap.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗺️ All Articles Sitemap</a>
                <a href="archive.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗂️ Monthly Archive</a>
            </div>
        </div>

        <div class="grid-container" id="articleGrid">""")

        for item in chunk:
            artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
            safe_title = str(judul).replace('"', '').replace("'", '').replace('/', '_').replace('\\', '_')
            rel_article_url = get_article_rel_url(judul, artikel_id)
            img_thumb = validate_image_url(gambar)
            category = detect_category(judul)
            sentiment = detect_sentiment(judul)
            source_name = extract_source_domain(link)
            read_mins, word_count, sentence_count = calculate_read_time(konten)
            depth_tier = get_depth_tier(word_count)
            difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)

            tgl_pub_label, rel_age, pub_dt_attr = format_relative_age(tanggal_publish)
            rel_badge = f" ({rel_age})" if rel_age else ""
            year_only = pub_dt_attr[:4] if pub_dt_attr else str(now_dt_local.year)

            html_parts.append(f"""
            <div class="article-card" id="artikel-{artikel_id}" data-id="{artikel_id}" data-url="{rel_article_url}" data-title="{escape_html_text(judul.lower())}" data-raw-title="{escape_html_text(safe_title)}" data-category="{category}" data-sentiment="{sentiment}" data-source="{source_name.lower()}" data-source-label="{source_name}" data-date="{year_only}" data-readmins="{read_mins}">
                <div>
                    <a href="{rel_article_url}" style="text-decoration:none;">
                        <img src="{img_thumb}" alt="{escape_html_text(safe_title)}" loading="lazy">
                    </a>
                    <div class="badge-row">
                        <div>
                            <span class="cat-badge" onclick="filterByCategory('{category}', null)">{category}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">{sentiment}</span>
                        </div>
                        <span class="source-badge">🌐 {source_name}</span>
                    </div>
                    <h2><a href="{rel_article_url}">#{artikel_id}. {judul}</a></h2>
                    <div class="article-meta">📅 <time datetime="{pub_dt_attr or now_iso}">{tgl_pub_label}{rel_badge}</time> • ⏱️ {read_mins}m • {depth_tier} ({word_count} w, {difficulty_badge})</div>
                </div>
                <div class="card-actions">
                    <a class="btn" href="{rel_article_url}">📖 Read</a>
                    <button class="btn" style="background:#334155;" onclick="openModal({artikel_id})">👁️ Quick</button>
                    <button class="btn btn-save" id="save-btn-{artikel_id}" onclick="toggleBookmark({artikel_id})">🔖 Save</button>
                    <button class="btn btn-share" onclick="copyShareLink('{rel_article_url}', this)">🔗 Share</button>
                    <button class="btn btn-pdf" onclick="downloadPDF({artikel_id}, '{safe_title}')">📄 PDF</button>
                </div>
            </div>""")

        html_parts.append(f"""
        </div>
        <div class="pagination">
            {''.join(pagination_links)}
        </div>
        {internal_boost_html}
        <footer style="text-align:center; padding:24px 12px; border-top:1px solid var(--border); color:var(--text-muted); font-size:13px; display:flex; justify-content:center; gap:18px; flex-wrap:wrap;">
            <span>&copy; Global News Desk</span>
            <a href="about.html" style="color:var(--primary); text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:var(--primary); text-decoration:none;">HTML Sitemap</a>
            <a href="archive.html" style="color:var(--primary); text-decoration:none;">Archive</a>
            <a href="feed.xml" style="color:var(--primary); text-decoration:none;">RSS Feed</a>
        </footer>
    </div>

    <button class="back-to-top" id="backToTopBtn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑</button>

    <div id="articleModal" class="modal">
        <div class="modal-content" id="modalContainer" onscroll="onModalScroll()">
            <div class="modal-sticky-bar">
                <div class="progress-track"><div class="progress-fill" id="readingProgressBar"></div></div>
                <div class="modal-toolbar">
                    <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
                        <span style="font-size:12px; color:var(--text-muted); font-weight:600;">Font:</span>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(-1)">A-</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(1)">A+</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleFontFamily()">🔤 Style</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleLineSpacing()">📏 Spacing</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleWpmSpeed()">⚡ WPM (<span id="wpmLabel">200</span>)</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="toggleZenMode()" id="zenBtn">🧘 Zen</button>
                    </div>
                    <span class="close-modal" onclick="closeModal()">&times;</span>
                </div>
            </div>
            <div id="modalBody" onmouseup="handleTextHighlight(event)"></div>
        </div>
    </div>

    <div id="analyticsModal" class="modal">
        <div class="modal-content" style="max-width: 480px; padding: 30px;">
            <h3>📊 Reading Analytics Dashboard</h3>
            <div id="analyticsContent" style="margin: 20px 0; font-size: 15px; line-height: 1.8;">
                <p><b>Total Articles Read:</b> <span id="statReadCount">0</span></p>
                <p><b>Total Saved Bookmarks:</b> <span id="statSavedCount">0</span></p>
                <p><b>Reading Streak:</b> <span id="statStreak">1 Day</span></p>
            </div>
            <button class="ctrl-btn" onclick="closeAnalyticsModal()" style="width:100%; padding: 10px;">Close</button>
        </div>
    </div>

    <script>
        let currentCategory = 'All';
        let modalFontSize = 16;
        let activeReadingId = null;
        let fontStyles = ['sans', 'serif', 'mono'];
        let currentFontIdx = 0;
        let spacingStyles = ['normal', 'relaxed', 'compact'];
        let currentSpacingIdx = 0;
        let wpmSpeeds = [150, 200, 300];
        let currentWpmIdx = 1;
        let autoScrollInterval = null;
        let selectedTextRange = null;

        function getSavedIds() {{
            try {{ return JSON.parse(localStorage.getItem('savedArticles') || '[]'); }} catch (e) {{ return []; }}
        }}
        function getHistoryIds() {{
            try {{ return JSON.parse(localStorage.getItem('readHistory') || '[]'); }} catch (e) {{ return []; }}
        }}
        function recordClick(id) {{
            let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
            pop[id] = (pop[id] || 0) + 1;
            localStorage.setItem('popularClicks', JSON.stringify(pop));
        }}
        function recordHistory(id) {{
            let hist = getHistoryIds().filter(x => x !== id);
            hist.unshift(id);
            if (hist.length > 50) hist.pop();
            localStorage.setItem('readHistory', JSON.stringify(hist));
        }}
        function exportHistoryJSON() {{
            let data = {{ saved: getSavedIds(), history: getHistoryIds(), exportedAt: new Date().toISOString() }};
            let blob = new Blob([JSON.stringify(data, null, 2)], {{type: 'application/json'}});
            let url = URL.createObjectURL(blob);
            let a = document.createElement('a');
            a.href = url;
            a.download = 'reader_history_backup.json';
            a.click();
        }}
        function openAnalyticsModal() {{
            let streak = parseInt(localStorage.getItem('readerStreak') || '1');
            document.getElementById('statReadCount').innerText = getHistoryIds().length;
            document.getElementById('statSavedCount').innerText = getSavedIds().length;
            document.getElementById('statStreak').innerText = `${{streak}} ${{streak === 1 ? 'Day' : 'Days'}}`;
            document.getElementById('analyticsModal').style.display = 'flex';
        }}
        function closeAnalyticsModal() {{ document.getElementById('analyticsModal').style.display = 'none'; }}
        function applyCustomColor(color) {{
            document.documentElement.style.setProperty('--primary', color);
            localStorage.setItem('customPrimaryColor', color);
        }}
        let savedColor = localStorage.getItem('customPrimaryColor');
        if (savedColor) {{
            document.documentElement.style.setProperty('--primary', savedColor);
            let picker = document.getElementById('customColorPicker');
            if (picker) picker.value = savedColor;
        }}
        function startVoiceSearch() {{
            if (!('webkitSpeechRecognition' in window) && !('SpeechRecognition' in window)) {{
                alert('Voice search is not supported in this browser.');
                return;
            }}
            let SpeechRecognition = window.SpeechRecognition || window.webkitSpeechRecognition;
            let recognition = new SpeechRecognition();
            recognition.lang = 'en-US';
            recognition.onresult = function(event) {{
                document.getElementById('searchInput').value = event.results[0][0].transcript;
                filterArticles();
            }};
            recognition.start();
        }}
        function checkStreak() {{
            let lastVisit = localStorage.getItem('lastVisitDate');
            let streak = parseInt(localStorage.getItem('readerStreak') || '1');
            let today = new Date().toISOString().slice(0, 10);
            if (lastVisit !== today) {{
                if (lastVisit) {{
                    let diffDays = Math.ceil(Math.abs(new Date(today) - new Date(lastVisit)) / (1000 * 60 * 60 * 24));
                    if (diffDays === 1) streak += 1;
                    else if (diffDays > 1) streak = 1;
                }}
                localStorage.setItem('lastVisitDate', today);
                localStorage.setItem('readerStreak', streak);
            }}
            let badge = document.getElementById('streakBadge');
            if (badge) badge.innerText = `🔥 Streak: ${{streak}} ${{streak === 1 ? 'Day' : 'Days'}}`;
        }}
        function syncBookmarkUI() {{
            let saved = getSavedIds();
            document.getElementById('savedCount').innerText = saved.length;
            document.querySelectorAll('.btn-save').forEach(btn => {{
                let id = parseInt(btn.id.replace('save-btn-', ''));
                if (saved.includes(id)) {{ btn.classList.add('saved'); btn.innerText = '✅ Saved'; }}
                else {{ btn.classList.remove('saved'); btn.innerText = '🔖 Save'; }}
            }});
        }}
        function toggleBookmark(id) {{
            let saved = getSavedIds();
            saved = saved.includes(id) ? saved.filter(item => item !== id) : [...saved, id];
            localStorage.setItem('savedArticles', JSON.stringify(saved));
            syncBookmarkUI();
            if (currentCategory === 'SAVED') filterArticles();
        }}
        function savePersonalNote(id) {{ localStorage.setItem('note_' + id, document.getElementById('notes-' + id).value); }}
        function getFullArticleUrl(relUrl) {{
            return window.location.href.substring(0, window.location.href.lastIndexOf('/') + 1) + relUrl;
        }}
        function showQRCode(id, relUrl) {{
            let qrDiv = document.getElementById('qrcode-' + id);
            if (qrDiv.innerHTML !== '') {{ qrDiv.style.display = qrDiv.style.display === 'none' ? 'block' : 'none'; return; }}
            qrDiv.style.display = 'block';
            new QRCode(qrDiv, {{ text: getFullArticleUrl(relUrl), width: 140, height: 140 }});
        }}
        function handleTextHighlight(event) {{
            let selection = window.getSelection();
            let popup = document.getElementById('floatingNotePopup');
            if (!selection.isCollapsed && selection.rangeCount > 0) {{
                selectedTextRange = selection.getRangeAt(0);
                popup.style.top = (event.pageY - 40) + 'px';
                popup.style.left = event.pageX + 'px';
                popup.style.display = 'block';
            }} else {{
                popup.style.display = 'none';
            }}
        }}
        function quickSaveHighlightToNotes() {{
            if (!selectedTextRange || !activeReadingId) return;
            let span = document.createElement('mark');
            span.appendChild(selectedTextRange.extractContents());
            selectedTextRange.insertNode(span);
            let textarea = document.getElementById('notes-' + activeReadingId);
            if (textarea) {{
                textarea.value = (textarea.value ? textarea.value + '\\n- ' : '- ') + span.innerText;
                savePersonalNote(activeReadingId);
            }}
            document.getElementById('floatingNotePopup').style.display = 'none';
            window.getSelection().removeAllRanges();
        }}
        function cycleThemeMode() {{
            let current = localStorage.getItem('themeMode') || 'light';
            let next = 'light';
            document.body.classList.remove('dark-mode', 'sepia-mode', 'oled-mode');
            if (current === 'light') {{ next = 'dark'; document.body.classList.add('dark-mode'); }}
            else if (current === 'dark') {{ next = 'sepia'; document.body.classList.add('sepia-mode'); }}
            else if (current === 'sepia') {{ next = 'oled'; document.body.classList.add('oled-mode'); }}
            localStorage.setItem('themeMode', next);
            updateThemeButtonText(next);
        }}
        function updateThemeButtonText(mode) {{
            let btn = document.getElementById('themeBtn');
            if (!btn) return;
            if (mode === 'dark') btn.innerText = '🌙 Dark';
            else if (mode === 'sepia') btn.innerText = '📜 Sepia';
            else if (mode === 'oled') btn.innerText = '⬛ OLED';
            else btn.innerText = '☀️ Light';
        }}
        let savedTheme = localStorage.getItem('themeMode') || (new Date().getHours() >= 18 ? 'dark' : 'light');
        if (savedTheme === 'dark') document.body.classList.add('dark-mode');
        else if (savedTheme === 'sepia') document.body.classList.add('sepia-mode');
        else if (savedTheme === 'oled') document.body.classList.add('oled-mode');
        updateThemeButtonText(savedTheme);
        function cycleFontFamily() {{
            currentFontIdx = (currentFontIdx + 1) % fontStyles.length;
            let st = fontStyles[currentFontIdx];
            document.body.classList.remove('font-serif', 'font-mono');
            if (st === 'serif') document.body.classList.add('font-serif');
            if (st === 'mono') document.body.classList.add('font-mono');
        }}
        function cycleLineSpacing() {{
            currentSpacingIdx = (currentSpacingIdx + 1) % spacingStyles.length;
            let sp = spacingStyles[currentSpacingIdx];
            document.body.classList.remove('spacing-relaxed', 'spacing-compact');
            if (sp === 'relaxed') document.body.classList.add('spacing-relaxed');
            if (sp === 'compact') document.body.classList.add('spacing-compact');
        }}
        function cycleWpmSpeed() {{
            currentWpmIdx = (currentWpmIdx + 1) % wpmSpeeds.length;
            document.getElementById('wpmLabel').innerText = wpmSpeeds[currentWpmIdx];
            if (activeReadingId) onModalScroll();
        }}
        function toggleZenMode() {{
            document.body.classList.toggle('zen-mode');
            document.getElementById('zenBtn').innerText = document.body.classList.contains('zen-mode') ? '⚡ Exit Zen' : '🧘 Zen';
        }}
        function toggleAutoScroll(btn) {{
            if (autoScrollInterval) {{
                clearInterval(autoScrollInterval); autoScrollInterval = null;
                btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
            }} else {{
                btn.innerText = '⏹️ Stop Scroll'; btn.style.background = '#dc2626';
                let container = document.getElementById('modalContainer');
                autoScrollInterval = setInterval(() => {{
                    if (container.scrollTop + container.clientHeight >= container.scrollHeight) {{
                        clearInterval(autoScrollInterval); autoScrollInterval = null;
                        btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
                    }} else {{ container.scrollTop += 1.5; }}
                }}, 30);
            }}
        }}
        function searchTopic(keyword) {{ document.getElementById('searchInput').value = keyword; filterArticles(); }}
        function filterByCategory(category, btnElement) {{
            currentCategory = category;
            if (btnElement) {{
                document.querySelectorAll('.cat-btn').forEach(b => b.classList.remove('active'));
                btnElement.classList.add('active');
            }}
            filterArticles();
        }}
        function filterArticles() {{
            let input = document.getElementById('searchInput').value.toLowerCase();
            let saved = getSavedIds();
            let hist = getHistoryIds();
            let cards = document.getElementsByClassName('article-card');
            for (let i = 0; i < cards.length; i++) {{
                let id = parseInt(cards[i].getAttribute('data-id'));
                let title = cards[i].getAttribute('data-title');
                let cat = cards[i].getAttribute('data-category');
                let source = cards[i].getAttribute('data-source');
                let matchText = input.startsWith('source:') ? source.includes(input.replace('source:', '').trim()) : title.includes(input);
                let matchCat = true;
                if (currentCategory === 'SAVED') matchCat = saved.includes(id);
                else if (currentCategory === 'HISTORY') matchCat = hist.includes(id);
                else if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    matchCat = (pop[id] || 0) > 0;
                }}
                else if (currentCategory !== 'All') matchCat = (cat === currentCategory);
                cards[i].style.display = (matchText && matchCat) ? "" : "none";
            }}
        }}
        function sortArticles() {{
            let order = document.getElementById('sortOrder').value;
            let grid = document.getElementById('articleGrid');
            let cards = Array.from(grid.getElementsByClassName('article-card'));
            cards.sort((a, b) => {{
                let idA = parseInt(a.getAttribute('data-id'));
                let idB = parseInt(b.getAttribute('data-id'));
                if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    let pA = pop[idA] || 0, pB = pop[idB] || 0;
                    if (pA !== pB) return pB - pA;
                }}
                return order === 'newest' ? (idB - idA) : (idA - idB);
            }});
            cards.forEach(c => grid.appendChild(c));
        }}
        function openRandomArticle() {{
            let cards = Array.from(document.getElementsByClassName('article-card')).filter(c => c.style.display !== 'none');
            if (!cards.length) return;
            openModal(parseInt(cards[Math.floor(Math.random() * cards.length)].getAttribute('data-id')));
        }}
        async function fetchArticleBodyHtml(relUrl) {{
            const resp = await fetch(relUrl);
            if (!resp.ok) throw new Error('Failed to load article');
            const text = await resp.text();
            const doc = new DOMParser().parseFromString(text, 'text/html');
            const wrapper = doc.querySelector('.article-wrapper');
            if (!wrapper) return '<p>Unable to load article preview.</p>';
            wrapper.querySelectorAll('.top-nav, script, footer').forEach(el => el.remove());
            wrapper.querySelectorAll('a[href]').forEach(a => {{
                const h = a.getAttribute('href');
                if (h && !h.startsWith('http') && !h.startsWith('#') && !h.startsWith('../')) {{
                    a.setAttribute('href', 'artikel/' + h);
                }} else if (h && h.startsWith('../')) {{
                    a.setAttribute('href', h.replace('../', ''));
                }}
            }});
            return wrapper.innerHTML;
        }}
        async function openModal(id) {{
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            let card = document.getElementById('artikel-' + id);
            if (!card) return;
            let relUrl = card.getAttribute('data-url');
            let safeTitle = card.getAttribute('data-raw-title') || '';
            let cat = card.getAttribute('data-category') || 'General';
            let sent = card.getAttribute('data-sentiment') || '';
            let src = card.getAttribute('data-source-label') || 'News Source';
            let tgl = card.getAttribute('data-date') || '-';
            let readMins = parseInt(card.getAttribute('data-readmins') || '2');
            let minLabel = readMins === 1 ? 'min' : 'mins';

            activeReadingId = id;
            recordClick(id);
            recordHistory(id);

            let modalBody = document.getElementById('modalBody');
            modalBody.innerHTML = '<p style="padding:30px; text-align:center; color:var(--text-muted);">⏳ Loading full article...</p>';
            let container = document.getElementById('modalContainer');
            container.style.fontSize = modalFontSize + 'px';
            document.getElementById('articleModal').style.display = 'flex';
            document.getElementById('readingProgressBar').style.width = '0%';

            try {{
                let fetchedHtml = await fetchArticleBodyHtml(relUrl);
                let bodyId = 'modal-article-' + id;
                modalBody.innerHTML = `
                    <div id="${{bodyId}}">
                        <div class="badge-row" style="justify-content:flex-start;">
                            <span class="cat-badge" onclick="filterByCategory('${{cat}}', null); closeModal();">${{cat}}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">${{sent}}</span>
                            <span class="source-badge">🌐 ${{src}}</span>
                            <a href="${{relUrl}}" class="cat-badge" style="background:#10b981; color:#fff; text-decoration:none;">↗ Open Full Page</a>
                        </div>
                        <div class="social-share-bar">
                            <button class="share-pill" style="background:#25d366;" onclick="shareToSocial('whatsapp', '${{safeTitle}}', '${{relUrl}}')">💬 WhatsApp</button>
                            <button class="share-pill" style="background:#000000;" onclick="shareToSocial('twitter', '${{safeTitle}}', '${{relUrl}}')">✖ X / Twitter</button>
                            <button class="share-pill" style="background:#1877f2;" onclick="shareToSocial('facebook', '${{safeTitle}}', '${{relUrl}}')">f Facebook</button>
                            <button class="share-pill" style="background:#229ed9;" onclick="shareToSocial('telegram', '${{safeTitle}}', '${{relUrl}}')">✈ Telegram</button>
                            <button class="share-pill" style="background:#64748b;" onclick="copyFullArticleText('${{bodyId}}', this)">📋 Copy Text</button>
                            <button class="share-pill" style="background:#0f172a;" onclick="copyMarkdownText('${{safeTitle}}', '${{bodyId}}', this)">📝 Markdown</button>
                            <button class="share-pill" style="background:#0d6efd;" onclick="speakArticle('${{bodyId}}', this)">🔊 Listen</button>
                            <button class="share-pill" style="background:#475569;" onclick="printArticle('${{bodyId}}')">🖨️ Print</button>
                            <button class="share-pill" style="background:#7c3aed;" onclick="toggleAutoScroll(this)">📜 Auto-Scroll</button>
                            <button class="share-pill" style="background:#d97706;" onclick="copyCitation('${{safeTitle}}', '${{src}}', '${{tgl}}', this)">📌 Cite</button>
                            <button class="share-pill" style="background:#0284c7;" onclick="showQRCode(${{id}}, '${{relUrl}}')">📱 QR Code</button>
                        </div>
                        <div id="qrcode-${{id}}" style="display:none; text-align:center; margin:15px 0; padding:10px; background:#fff; border-radius:8px; width:fit-content; margin-left:auto; margin-right:auto;"></div>
                        <div style="margin: 15px 0; padding: 10px; background: var(--bg-color); border: 1px solid var(--border); border-radius: 8px;">
                            <textarea id="notes-${{id}}" placeholder="Write personal notes or highlight article text here..." style="width: 100%; height: 60px; background: transparent; border: none; color: var(--text-main); resize: vertical; outline: none; font-family: inherit;" oninput="savePersonalNote(${{id}})"></textarea>
                        </div>
                        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:10px;">
                            <div id="timeRemaining-${{id}}" style="font-size:12px; font-weight:600; color:var(--primary);">⏱️ ~${{readMins}} ${{minLabel}} left to finish</div>
                            <div id="readPct-${{id}}" style="font-size:12px; font-weight:700; color:var(--text-muted);">📖 0% read</div>
                        </div>
                        <hr style="border:0; border-top:1px solid var(--border); margin:15px 0;">
                        ${{fetchedHtml}}
                    </div>
                `;
                let savedNote = localStorage.getItem('note_' + id);
                if (savedNote) {{
                    let textarea = modalBody.querySelector('#notes-' + id);
                    if (textarea) textarea.value = savedNote;
                }}
                let savedScroll = localStorage.getItem('scrollPos_' + id);
                container.scrollTop = savedScroll ? parseInt(savedScroll) : 0;
            }} catch (e) {{
                window.location.href = relUrl;
            }}
        }}
        function closeModal() {{
            if (autoScrollInterval) {{ clearInterval(autoScrollInterval); autoScrollInterval = null; }}
            if (activeReadingId) localStorage.setItem('scrollPos_' + activeReadingId, document.getElementById('modalContainer').scrollTop);
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            document.body.classList.remove('zen-mode');
            document.getElementById('zenBtn').innerText = '🧘 Zen';
            document.getElementById('articleModal').style.display = 'none';
        }}
        function changeModalFont(delta) {{
            modalFontSize = Math.min(22, Math.max(13, modalFontSize + delta));
            document.getElementById('modalContainer').style.fontSize = modalFontSize + 'px';
        }}
        function onModalScroll() {{
            let container = document.getElementById('modalContainer');
            let scrollTop = container.scrollTop;
            let scrollHeight = container.scrollHeight - container.clientHeight;
            let pct = scrollHeight > 0 ? Math.round((scrollTop / scrollHeight) * 100) : 0;
            document.getElementById('readingProgressBar').style.width = pct + '%';
            if (activeReadingId) {{
                let timeEl = document.getElementById('modalBody').querySelector('#timeRemaining-' + activeReadingId);
                let pctEl = document.getElementById('modalBody').querySelector('#readPct-' + activeReadingId);
                let currentWpm = wpmSpeeds[currentWpmIdx];
                if (timeEl) {{
                    let cardEl = document.getElementById('artikel-' + activeReadingId);
                    let wordsText = cardEl ? cardEl.querySelector('.article-meta').innerText : '200 w';
                    let matchW = wordsText.match(/\\((\\d+)\\s+w/);
                    let totalWords = matchW ? parseInt(matchW[1]) : 250;
                    let remainingWords = Math.max(10, Math.round(totalWords * (1 - (scrollTop / (scrollHeight || 1)))));
                    let remainingMin = Math.max(1, Math.ceil(remainingWords / currentWpm));
                    let minWord = remainingMin === 1 ? 'min' : 'mins';
                    timeEl.innerText = `⏱️ ~${{remainingMin}} ${{minWord}} left (${{currentWpm}} WPM)`;
                }}
                if (pctEl) pctEl.innerText = `📖 ${{pct}}% read`;
            }}
        }}
        function jumpToSection(event, targetId) {{
            event.preventDefault();
            let target = document.getElementById('modalBody').querySelector('#' + targetId);
            if (target) target.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
        }}
        function copyShareLink(relUrl, btn) {{
            navigator.clipboard.writeText(getFullArticleUrl(relUrl)).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function shareToSocial(platform, title, relUrl) {{
            let url = encodeURIComponent(getFullArticleUrl(relUrl));
            let text = encodeURIComponent(title);
            let links = {{
                whatsapp: `https://api.whatsapp.com/send?text=${{text}}%20${{url}}`,
                twitter: `https://twitter.com/intent/tweet?text=${{text}}&url=${{url}}`,
                facebook: `https://www.facebook.com/sharer/sharer.php?u=${{url}}`,
                telegram: `https://t.me/share/url?url=${{url}}&text=${{text}}`
            }};
            if (links[platform]) window.open(links[platform], '_blank');
        }}
        function copyCitation(title, source, date, btn) {{
            let citeText = `Global News Desk. (${{date.slice(-4)}}). ${{title}}. Retrieved from ${{window.location.href}}`;
            navigator.clipboard.writeText(citeText).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Cited!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyFullArticleText(elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            navigator.clipboard.writeText(el.innerText.replace(/Read original article.*/g, '').trim()).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Text Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyMarkdownText(title, elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').trim();
            navigator.clipboard.writeText(`# ${{title}}\\n\\n${{text}}\\n\\n*Source: ${{window.location.href}}*`).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Markdown!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function printArticle(elementId) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let w = window.open('', '_blank');
            w.document.write('<html><head><title>Print Article</title><' + '/head><body style="font-family:sans-serif; padding:20px; line-height:1.6;">' + el.innerHTML + '<' + '/body><' + '/html>');
            w.document.close(); w.print();
        }}
        function speakArticle(elementId, btn) {{
            if (!('speechSynthesis' in window)) {{ alert('Text-to-speech is not supported in this browser.'); return; }}
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').replace(/Quick Jump:.*/g, '').trim();
            if (window.speechSynthesis.speaking) {{ window.speechSynthesis.cancel(); btn.innerText = '🔊 Listen'; return; }}
            let utterance = new SpeechSynthesisUtterance(text);
            utterance.lang = 'en-US';
            utterance.onend = () => {{ btn.innerText = '🔊 Listen'; }};
            window.speechSynthesis.speak(utterance);
            btn.innerText = '⏹️ Stop Audio';
        }}
        window.addEventListener('scroll', () => {{
            document.getElementById('backToTopBtn').style.display = window.scrollY > 400 ? 'block' : 'none';
        }});
        window.addEventListener('DOMContentLoaded', () => {{
            checkStreak();
            syncBookmarkUI();
            let hash = window.location.hash;
            if (hash && hash.startsWith('#artikel-')) openModal(hash.replace('#artikel-', ''));
        }});
        window.onclick = function(event) {{
            if (event.target == document.getElementById('articleModal')) closeModal();
            if (event.target == document.getElementById('analyticsModal')) closeAnalyticsModal();
        }};
        async function downloadPDF(id, filename) {{
            let card = document.getElementById('artikel-' + id);
            if (!card || typeof html2pdf === 'undefined') return;
            let relUrl = card.getAttribute('data-url');
            try {{
                let htmlStr = await fetchArticleBodyHtml(relUrl);
                let wrapper = document.createElement('div');
                wrapper.style.padding = '20px';
                wrapper.style.fontFamily = 'sans-serif';
                wrapper.innerHTML = htmlStr;
                await html2pdf().set({{
                    margin: 10, filename: filename + '.pdf',
                    image: {{ type: 'jpeg', quality: 0.98 }},
                    html2canvas: {{ scale: 2, useCORS: true }},
                    jsPDF: {{ unit: 'mm', format: 'a4', orientation: 'portrait' }}
                }}).from(wrapper).save();
            }} catch (e) {{
                alert('Unable to generate PDF for this article.');
            }}
        }}
    </script>
</body>
</html>""")

        full_page_html = "\n".join(html_parts)
        full_page_html = inject_prev_next_pagination_links(full_page_html, page_num, total_pages)
        full_page_html = defer_non_critical_scripts(full_page_html)
        full_page_html = add_image_dimensions_and_decoding(full_page_html)
        full_page_html = inject_pre_connect_hints(full_page_html)
        full_page_html = generate_security_headers_meta(full_page_html)
        full_page_html = inject_hreflang_and_locale_links(full_page_html, page_url)
        full_page_html = inject_feed_discovery_links(full_page_html, is_inside_subdir=False)
        full_page_html = inject_opengraph_site_and_image_tags(
            full_page_html,
            validate_image_url(chunk[0][3]) if chunk else DEFAULT_PLACEHOLDER_IMG,
            f"Interactive News Portal - {part_name}",
        )
        full_page_html = inject_canonical_self_reference_check(full_page_html, page_url)
        full_page_html = inject_theme_color_meta(full_page_html)
        full_page_html = inject_apple_mobile_web_app_meta(full_page_html)
        full_page_html = inject_revisit_after_meta(full_page_html, "1 hour")
        full_page_html = inject_prefers_color_scheme_meta(full_page_html)
        full_page_html = inject_dns_prefetch_for_cdns(full_page_html)
        full_page_html = add_fetchpriority_high_to_hero_image(full_page_html)
        full_page_html = ensure_html_lang_attribute(full_page_html, "en")
        full_page_html = add_skip_to_content_link(full_page_html)
        full_page_html = ensure_noscript_fallback_notice(full_page_html)
        full_page_html = register_service_worker_snippet(full_page_html)
        full_page_html = deduplicate_jsonld_scripts(full_page_html)
        with open(output_file, "w", encoding="utf-8") as f:
            f.write(full_page_html)

        print(f"✅ Katalog Grid HTML: {output_file} ({len(chunk)} artikel) | Domain: {BASE_URL}")

    return total_pages, single_article_urls, category_urls


# --- CHECKPOINTING, BATCHING, QUALITY & SEO TOOLS ---

CHECKPOINT_FILE = "rss_checkpoint.json"


def load_checkpoint():
    """Membaca indeks RSS terakhir yang sudah diproses agar bisa lanjut tanpa ulang dari 0."""
    if os.path.exists(CHECKPOINT_FILE):
        try:
            with open(CHECKPOINT_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {"last_index": 0, "updated_at": None}


def save_checkpoint(last_index, total_feeds):
    """Menyimpan posisi indeks RSS terakhir ke file checkpoint."""
    data = {
        "last_index": last_index,
        "total_feeds": total_feeds,
        "updated_at": format_iso_local(now_local())
    }
    with open(CHECKPOINT_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)


def get_rss_batch(rss_urls, batch_size=300):
    """Mengambil potongan (batch) RSS sesuai checkpoint agar aman dari timeout GitHub Actions."""
    total = len(rss_urls)
    if total == 0:
        return [], 0, 0
    cp = load_checkpoint()
    start_idx = int(cp.get("last_index", 0))
    if start_idx >= total:
        start_idx = 0
    end_idx = min(start_idx + batch_size, total)
    return rss_urls[start_idx:end_idx], start_idx, end_idx


def clean_and_dedupe_rss_file(file_path=RSS_FILE):
    """Membersihkan baris kosong, spasi berlebih, dan menghapus URL RSS duplikat di rss_list.txt."""
    if not os.path.exists(file_path):
        return 0
    seen = set()
    cleaned = []
    with open(file_path, "r", encoding="utf-8") as f:
        for line in f:
            url = line.strip()
            if not url or url.startswith("#"):
                continue
            if url not in seen:
                seen.add(url)
                cleaned.append(url)
    with open(file_path, "w", encoding="utf-8") as f:
        f.write("\n".join(cleaned) + ("\n" if cleaned else ""))
    return len(cleaned)


def log_dead_feed(feed_url, reason="Empty or Error"):
    """Mencatat RSS feed yang mati/error ke dead_feeds.log agar mudah dievaluasi."""
    try:
        with open("dead_feeds.log", "a", encoding="utf-8") as f:
            f.write(f"[{format_iso_local(now_local())}] {feed_url} -> {reason}\n")
    except Exception:
        pass


def extract_seo_keywords(title, max_keywords=6):
    """Mengekstrak kata kunci relevan dari judul untuk tag meta keywords artikel."""
    words = re.findall(r'\b[a-zA-Z]{4,}\b', str(title).lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    unique_kw = list(dict.fromkeys(filtered))[:max_keywords]
    return ", ".join(unique_kw) if unique_kw else "news, update, technology, global"


def sanitize_html_content(raw_html):
    """Membersihkan tag berbahaya (iframe asing, script liar, form, event inline) sebelum disimpan."""
    if not raw_html:
        return ""
    soup = BeautifulSoup(raw_html, "html.parser")
    for bad in soup(["script", "style", "iframe", "object", "embed", "form"]):
        bad.decompose()
    for tag in soup.find_all(True):
        for attr in list(tag.attrs):
            if attr.lower().startswith("on"):
                del tag.attrs[attr]
    return str(soup)


def cleanup_orphan_html_files(valid_ids):
    """Menghapus file HTML statis lama di folder /artikel/ yang ID-nya sudah terhapus dari database."""
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    if not os.path.exists(artikel_path_dir):
        return 0
    valid_id_set = {str(i) for i in valid_ids}
    removed = 0
    for fname in os.listdir(artikel_path_dir):
        if fname.endswith(".html"):
            match = re.search(r'-(\d+)\.html$', fname)
            if match and match.group(1) not in valid_id_set:
                try:
                    os.remove(os.path.join(artikel_path_dir, fname))
                    removed += 1
                except Exception:
                    pass
    return removed


def generate_category_stats_summary(rows):
    """Menghitung statistik distribusi artikel per kategori dan sumber domain ke category_stats.json."""
    cat_counter = Counter()
    source_counter = Counter()
    for row in rows:
        cat_counter[detect_category(row[1])] += 1
        source_counter[extract_source_domain(row[6])] += 1
    stats = {
        "generated_at": format_iso_local(now_local()),
        "total_articles": len(rows),
        "by_category": dict(cat_counter),
        "top_sources": dict(source_counter.most_common(15))
    }
    with open(os.path.join(OUTPUT_DIR, "category_stats.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=2, ensure_ascii=False)
    return stats


def verify_build_health():
    """Memvalidasi apakah file hasil build utama (index.html, sitemap.xml, feed.xml, robots.txt, 404.html) valid."""
    required_files = ["index.html", "sitemap.xml", "feed.xml", "robots.txt", "404.html"]
    health = {}
    for fname in required_files:
        fpath = os.path.join(OUTPUT_DIR, fname)
        exists = os.path.exists(fpath)
        size = os.path.getsize(fpath) if exists else 0
        health[fname] = {"ok": exists and size > 100, "bytes": size}
    return health


def estimate_reading_difficulty(word_count, sentence_count=1):
    """Menghitung tingkat kesulitan baca artikel berdasarkan rata-rata kata per kalimat."""
    safe_sentences = max(1, sentence_count)
    avg_words = word_count / safe_sentences
    if avg_words <= 14:
        return "🟢 Easy"
    elif avg_words <= 22:
        return "🟡 Moderate"
    return "🔴 Dense"


def normalize_article_title(title):
    """Membersihkan spasi ganda, karakter kontrol, dan tanda baca berlebih pada judul."""
    if not title:
        return "Untitled Article"
    cleaned = re.sub(r'[\r\n\t]+', ' ', str(title))
    cleaned = re.sub(r'\s{2,}', ' ', cleaned).strip()
    return cleaned[:220]


def is_duplicate_by_title_similarity(title, existing_titles, threshold=0.85):
    """Mendeteksi judul yang hampir identik (duplikat semu) meski URL tracking parameternya berbeda."""
    norm_a = set(re.findall(r'\b[a-z0-9]{3,}\b', str(title).lower()))
    if not norm_a:
        return False
    for ex in existing_titles:
        norm_b = set(re.findall(r'\b[a-z0-9]{3,}\b', str(ex).lower()))
        if not norm_b:
            continue
        jaccard = len(norm_a & norm_b) / len(norm_a | norm_b)
        if jaccard >= threshold:
            return True
    return False


def strip_tracking_params(url):
    """Menghapus parameter pelacakan umum (utm_*, fbclid, gclid, ref) dari URL artikel."""
    if not url:
        return ""
    cleaned = re.sub(r'([?&])(utm_[a-zA-Z0-9_-]+|fbclid|gclid|ref|igshid)=[^&]*', r'\1', str(url))
    cleaned = re.sub(r'[?&]+$', '', cleaned)
    cleaned = cleaned.replace('?&', '?')
    return cleaned


def validate_image_url(img_url):
    """Memastikan URL gambar valid (http/https) dan bukan data URI atau path rusak."""
    if not img_url or not isinstance(img_url, str):
        return DEFAULT_PLACEHOLDER_IMG
    img_url = img_url.strip()
    if img_url.startswith("https://") or img_url.startswith("http://"):
        return img_url
    return DEFAULT_PLACEHOLDER_IMG


def generate_meta_keywords_tag(title):
    """Menghasilkan tag HTML <meta name="keywords"> siap pakai dari fungsi ekstraksi keyword."""
    kw_str = extract_seo_keywords(title, max_keywords=6)
    safe_kw = kw_str.replace('"', '&quot;')
    return f'<meta name="keywords" content="{safe_kw}">'


def count_database_articles(db_path=DB_PATH):
    """Menghitung jumlah baris artikel aktif secara cepat di database SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        cnt = cur.fetchone()[0]
        conn.close()
        return int(cnt)
    except Exception:
        return 0


def write_github_step_summary(summary_text):
    """Menulis ringkasan eksekusi ke $GITHUB_STEP_SUMMARY jika berjalan di GitHub Actions."""
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return False
    try:
        with open(summary_path, "a", encoding="utf-8") as f:
            f.write(summary_text + "\n")
        return True
    except Exception:
        return False


def get_checkpoint_progress_percent(rss_urls):
    """Menghitung persentase progres antrean RSS berdasarkan file checkpoint saat ini."""
    total = len(rss_urls)
    if total == 0:
        return 100.0
    cp = load_checkpoint()
    idx = min(max(0, int(cp.get("last_index", 0))), total)
    return round((idx / total) * 100, 2)


def reset_checkpoint_if_completed(total_feeds):
    """Mereset checkpoint ke 0 jika indeks terakhir sudah mencapai atau melebihi total RSS."""
    cp = load_checkpoint()
    if total_feeds > 0 and int(cp.get("last_index", 0)) >= total_feeds:
        save_checkpoint(0, total_feeds)
        return True
    return False


def ping_indexnow(urls, indexnow_key=None):
    """Mengirim URL artikel terbaru & homepage ke IndexNow API jika INDEXNOW_KEY tersedia."""
    key = indexnow_key or os.environ.get("INDEXNOW_KEY", "").strip()
    if not key or not urls:
        return False
    try:
        host = urlparse(BASE_URL).netloc
        payload = {
            "host": host,
            "key": key,
            "urlList": deduplicate_urls_preserve_order(list(urls))[:1000],
        }
        resp = requests.post("https://api.indexnow.org/indexnow", json=payload, timeout=10)
        return resp.status_code in (200, 202)
    except Exception:
        return False


def escape_html_text(text):
    """1. Mengamankan karakter HTML khusus (&, <, >, kutip) untuk judul atau atribut meta."""
    return html.escape(str(text or ""), quote=True)


def compute_content_hash(text_html):
    """2. Membuat fingerprint SHA-256 isi artikel polos untuk mendeteksi konten duplikat."""
    plain = BeautifulSoup(str(text_html or ""), "html.parser").get_text(" ", strip=True).lower()
    normalized = re.sub(r'\s+', ' ', plain).strip()
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def filter_stale_articles(rows, max_age_hours=DB_RETENTION_HOURS):
    """3. Menyaring artikel agar hanya mempertahankan artikel dalam rentang `max_age_hours` jam terakhir (UTC-aware)."""
    if not max_age_hours or max_age_hours <= 0:
        return list(rows)
    cutoff = now_utc() - timedelta(hours=float(max_age_hours))
    kept = []
    for row in rows:
        raw_date = row[4] if len(row) > 4 else None
        dt = parse_to_utc(raw_date)
        if dt is None or dt >= cutoff:
            kept.append(row)
    return kept


def purge_stale_articles_by_age(db_path=DB_PATH, max_age_hours=DB_RETENTION_HOURS, min_keep=20):
    """Membersihkan artikel kedaluwarsa di SQLite sambil menjaga minimal `min_keep` artikel terbaru agar portal tidak kosong."""
    if not max_age_hours or max_age_hours <= 0 or not os.path.exists(db_path):
        return 0
    try:
        cutoff = now_utc() - timedelta(hours=float(max_age_hours))
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT id, tanggal_publish FROM artikel ORDER BY id DESC")
        all_items = cur.fetchall()
        stale_ids = []
        for idx, (aid, tgl_pub) in enumerate(all_items):
            if idx < min_keep:
                continue
            dt = parse_to_utc(tgl_pub)
            if dt is not None and dt < cutoff:
                stale_ids.append((aid,))
        if stale_ids:
            cur.executemany("DELETE FROM artikel WHERE id = ?", stale_ids)
            conn.commit()
        conn.close()
        return len(stale_ids)
    except Exception:
        return 0


def summarize_feed_domains(rss_urls, top_n=10):
    """4. Meringkas domain sumber RSS terbanyak dari daftar feed."""
    counter = Counter()
    for url in rss_urls:
        netloc = urlparse(str(url).strip()).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        if netloc:
            counter[netloc] += 1
    return counter.most_common(top_n)


def prune_dead_feeds_log(log_path="dead_feeds.log", max_lines=500):
    """5. Membatasi ukuran dead_feeds.log agar hanya menyimpan `max_lines` baris terbaru."""
    if not os.path.exists(log_path):
        return 0
    try:
        with open(log_path, "r", encoding="utf-8") as f:
            lines = f.readlines()
        if len(lines) <= max_lines:
            return len(lines)
        trimmed = lines[-max_lines:]
        with open(log_path, "w", encoding="utf-8") as f:
            f.writelines(trimmed)
        return len(trimmed)
    except Exception:
        return 0


def build_search_index_json(rows, limit=1000):
    """6. Membuat api/search_index.json ringan berisi metadata pencarian cepat lintas halaman."""
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    index_items = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, _, tanggal_publish, _, link = row
        index_items.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_rel_url(judul, artikel_id),
            "category": detect_category(judul),
            "source": extract_source_domain(link),
            "published": format_iso_local(tanggal_publish) if tanggal_publish else "",
        })
    out_path = os.path.join(api_dir, "search_index.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(index_items, f, ensure_ascii=False, separators=(",", ":"))
    return out_path


def generate_json_feed(rows, limit=30):
    """7. Membuat feed.json berstandar JSON Feed 1.1 sebagai pelengkap feed.xml."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    items = []
    for row in list(rows)[:limit]:
        artikel_id, judul, konten, gambar, tanggal_publish, _, _ = row
        plain = BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)
        items.append({
            "id": str(artikel_id),
            "url": get_article_abs_url(judul, artikel_id),
            "title": judul,
            "content_text": plain[:500],
            "image": validate_image_url(gambar),
            "date_published": format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local(),
            "language": "en",
            "tags": [detect_category(judul)],
        })
    feed_payload = {
        "version": "https://jsonfeed.org/version/1.1",
        "title": "Global News Desk - English JSON Feed",
        "home_page_url": f"{BASE_URL}/",
        "feed_url": f"{BASE_URL}/feed.json",
        "items": items,
    }
    out_path = os.path.join(OUTPUT_DIR, "feed.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(feed_payload, f, indent=2, ensure_ascii=False)
    return out_path


def generate_archive_index_page(rows):
    """8. Membuat halaman archive.html yang mengelompokkan artikel per bulan (YYYY-MM)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        dt = parse_to_utc(row[4])
        month_key = dt.astimezone(LOCAL_TZ).strftime("%Y-%m") if dt else "Undated"
        grouped[month_key].append(row)

    sections = []
    for month_key in sorted(grouped.keys(), reverse=True):
        links = []
        for row in grouped[month_key][:100]:
            aid, judul = row[0], escape_html_text(row[1])
            rel_url = get_article_rel_url(row[1], aid)
            links.append(f'<li style="margin-bottom:6px;"><a href="{rel_url}" style="color:var(--primary); text-decoration:none;">#{aid}. {judul}</a></li>')
        sections.append(f'<section style="margin-bottom:24px;"><h2>📅 {month_key} ({len(grouped[month_key])})</h2><ul style="padding-left:20px;">{"".join(links)}</ul></section>')

    html_archive = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>News Archive | Interactive News Portal</title>
    <link rel="canonical" href="{BASE_URL}/archive.html">
    <style>
        :root {{ --bg-color:#f8fafc; --text-main:#1e293b; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); max-width:900px; margin:0 auto; padding:24px; line-height:1.6; }}
    </style>
</head>
<body>
    <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
    <h1>🗂️ Monthly News Archive</h1>
    {''.join(sections) if sections else '<p>No archived articles yet.</p>'}
</body>
</html>"""
    html_archive = apply_shared_page_theme_and_footer(html_archive)
    out_path = os.path.join(OUTPUT_DIR, "archive.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_archive)
    return out_path


def generate_humans_txt():
    """9. Membuat file humans.txt standar berisi info situs dan jadwal pembaruan."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    out_path = os.path.join(OUTPUT_DIR, "humans.txt")
    content = (
        "/* TEAM */\n"
        "Site: Global News Desk - Interactive News Portal\n"
        f"URL: {BASE_URL}\n"
        "\n/* SITE */\n"
        f"Last update: {format_iso_local(now_local())}\n"
        "Language: English\n"
        "Standards: HTML5, CSS3, RSS 2.0, JSON Feed 1.1\n"
        "Generator: Python RSS Static Portal Builder\n"
    )
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return out_path


def write_cname_if_configured(custom_domain=None):
    """10. Menulis file CNAME untuk GitHub Pages jika CUSTOM_DOMAIN diset di environment."""
    domain = (custom_domain or os.environ.get("CUSTOM_DOMAIN", "")).strip()
    if not domain:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    cname_path = os.path.join(OUTPUT_DIR, "CNAME")
    with open(cname_path, "w", encoding="utf-8") as f:
        f.write(domain + "\n")
    return cname_path


def normalize_feed_url(url):
    """1. Menormalkan URL RSS (memastikan skema http/https dan menghapus fragment #)."""
    if not url:
        return ""
    raw = str(url).strip()
    if raw.startswith("//"):
        raw = "https:" + raw
    parsed = urlparse(raw)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        return ""
    return urlunparse((parsed.scheme.lower(), parsed.netloc.lower(), parsed.path or "/", "", parsed.query, ""))


def is_valid_http_url(url):
    """2. Memeriksa apakah URL memiliki skema http/https serta host yang valid."""
    if not url:
        return False
    parsed = urlparse(str(url).strip())
    return parsed.scheme.lower() in ("http", "https") and bool(parsed.netloc)


def resolve_relative_urls(html_content, base_url):
    """3. Mengubah tautan/gambar relatif di dalam HTML artikel menjadi URL absolut."""
    if not html_content or not base_url:
        return html_content
    try:
        soup = BeautifulSoup(html_content, "html.parser")
        for tag, attr in [("a", "href"), ("img", "src")]:
            for el in soup.find_all(tag):
                val = el.get(attr)
                if val and not val.startswith(("#", "mailto:", "javascript:", "data:")):
                    el[attr] = urljoin(base_url, val.strip())
        return str(soup)
    except Exception:
        return html_content


def extract_top_keywords_from_text(text, top_n=8):
    """4. Mengambil kata kunci frekuensi tertinggi dari teks artikel di luar STOP_WORDS."""
    words = re.findall(r"\b[a-zA-Z]{4,}\b", str(text or "").lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    counts = Counter(filtered)
    return [word for word, _ in counts.most_common(top_n)]


def calculate_word_density(text, keyword):
    """5. Menghitung persentase kepadatan keyword tertentu di dalam teks artikel."""
    words = re.findall(r"\b\w+\b", str(text or "").lower())
    if not words or not keyword:
        return 0.0
    kw_tokens = re.findall(r"\b\w+\b", str(keyword).lower())
    if not kw_tokens:
        return 0.0
    if len(kw_tokens) == 1:
        matches = sum(1 for w in words if w == kw_tokens[0])
    else:
        joined = " ".join(words)
        target = " ".join(kw_tokens)
        matches = len(re.findall(r"\b" + re.escape(target) + r"\b", joined))
    return round((matches / len(words)) * 100, 2)


def is_duplicate_content_hash(content_hash, seen_hashes):
    """6. Mengecek apakah hash konten artikel sudah pernah ada pada kumpulan hash sebelumnya."""
    if not content_hash or not seen_hashes:
        return False
    return content_hash in seen_hashes


def purge_old_articles_from_db(db_path=DB_PATH, keep_latest=MAX_DB_ARTICLES):
    """7. Menghapus artikel lama di SQLite sehingga jumlah baris tetap batas maksimum."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        before = cur.fetchone()[0]
        cur.execute(
            "DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT ?)",
            (int(keep_latest),),
        )
        conn.commit()
        cur.execute("SELECT COUNT(*) FROM artikel")
        after = cur.fetchone()[0]
        conn.close()
        return max(0, before - after)
    except Exception:
        return 0


def export_opml_subscriptions(rss_urls, output_path=None, max_items=5000):
    """8. Mengekspor daftar RSS aktif ke format OPML agar mudah diimpor ke RSS reader."""
    target = output_path or os.path.join(OUTPUT_DIR, "feeds.opml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    outlines = []
    for url in list(rss_urls)[:max_items]:
        clean_url = normalize_feed_url(url)
        if not clean_url:
            continue
        title = xml_escape(extract_source_domain(clean_url))
        esc_url = xml_escape(clean_url)
        outlines.append(f'    <outline type="rss" text="{title}" title="{title}" xmlUrl="{esc_url}"/>')
    opml_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<opml version="2.0">\n'
        "  <head><title>Global News Desk RSS Feeds</title></head>\n"
        "  <body>\n"
        + "\n".join(outlines)
        + ("\n" if outlines else "")
        + "  </body>\n</opml>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(opml_xml)
    return target


def generate_sitemap_index(page_sitemaps, output_path=None):
    """9. Membuat sitemapindex.xml dengan lastmod timestamp lengkap agar Google langsung mengenali pembaruan per jam."""
    target = output_path or os.path.join(OUTPUT_DIR, "sitemapindex.xml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    now_iso = format_iso_local(now_local())
    entries = []
    for sm in page_sitemaps:
        loc = sm if str(sm).startswith("http") else f"{BASE_URL}/{str(sm).lstrip('/')}"
        entries.append(f"  <sitemap><loc>{xml_escape(loc)}</loc><lastmod>{now_iso}</lastmod></sitemap>")
    xml_doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</sitemapindex>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(xml_doc)
    return target


def append_build_history_log(metrics_dict, log_path=None):
    """10. Mencatat riwayat metrik tiap proses build dalam format JSON Lines (.jsonl)."""
    target = log_path or os.path.join(OUTPUT_DIR, "build_history.jsonl")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    record = {"timestamp": format_iso_local(now_local()), **(metrics_dict or {})}
    with open(target, "a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")
    return target


# --- 10 FAST-INDEXING & CRAWL ACCELERATION FUNCTIONS ---

def generate_google_news_sitemap(rows, hours=NEWS_SITEMAP_HOURS):
    """1. Membuat news-sitemap.xml khusus artikel terbaru (default 1 jam, fallback 48 jam) dengan skema Google News."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    current_utc = now_utc()
    cutoff = current_utc - timedelta(hours=float(hours))

    def _collect(cutoff_dt):
        collected = []
        for row in rows:
            artikel_id, judul, _, _, tanggal_publish, _, _ = row
            pub_dt = parse_to_utc(tanggal_publish)
            if pub_dt is not None and pub_dt >= cutoff_dt:
                pub_iso = pub_dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                loc = xml_escape(get_article_abs_url(judul, artikel_id))
                title_esc = xml_escape(str(judul)[:110])
                collected.append(
                    f"  <url>\n"
                    f"    <loc>{loc}</loc>\n"
                    f"    <news:news>\n"
                    f"      <news:publication>\n"
                    f"        <news:name>Global News Desk</news:name>\n"
                    f"        <news:language>en</news:language>\n"
                    f"      </news:publication>\n"
                    f"      <news:publication_date>{pub_iso}</news:publication_date>\n"
                    f"      <news:title>{title_esc}</news:title>\n"
                    f"    </news:news>\n"
                    f"  </url>"
                )
            if len(collected) >= 1000:
                break
        return collected

    recent_items = _collect(cutoff)
    if not recent_items:
        recent_items = _collect(current_utc - timedelta(hours=48))

    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:news="http://www.google.com/schemas/sitemap-news/0.9">\n'
        + "\n".join(recent_items)
        + ("\n" if recent_items else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "news-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def generate_image_sitemap(rows, limit=2000):
    """2. Membuat image-sitemap.xml agar gambar artikel cepat terindeks di Google Images."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    entries = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, gambar, _, _, _ = row
        img_url = validate_image_url(gambar)
        if not img_url or img_url == DEFAULT_PLACEHOLDER_IMG:
            continue
        loc = xml_escape(get_article_abs_url(judul, artikel_id))
        img_loc = xml_escape(img_url)
        title_esc = xml_escape(str(judul)[:110])
        entries.append(
            f"  <url>\n"
            f"    <loc>{loc}</loc>\n"
            f"    <image:image>\n"
            f"      <image:loc>{img_loc}</image:loc>\n"
            f"      <image:title>{title_esc}</image:title>\n"
            f"    </image:image>\n"
            f"  </url>"
        )
    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:image="http://www.google.com/schemas/sitemap-image/1.1">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "image-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def ping_websub_hub(feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Mengirim sinyal push instan ke Google PubSubHubbub / WebSub saat feed diperbarui."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    try:
        resp = requests.post(
            hub_url,
            data={"hub.mode": "publish", "hub.url": target_feed},
            timeout=10,
        )
        return resp.status_code in (200, 202, 204)
    except Exception:
        return False


def generate_html_sitemap_page(rows, limit=1500):
    """4. Membuat sitemap.html datar agar crawler menjangkau semua artikel dalam 1 klik dari beranda."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    links_html = []
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        rel_url = get_article_rel_url(judul, aid)
        date_str, rel_age, _ = format_relative_age(tgl)
        rel_suffix = f" - {rel_age}" if rel_age else ""
        links_html.append(
            f'<li><span style="color:#64748b;font-size:12px;">[{escape_html_text(date_str + rel_suffix)}]</span> '
            f'<a href="{rel_url}">#{aid}. {escape_html_text(judul)}</a></li>'
        )
    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>HTML Sitemap - All Articles | Interactive News Portal</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{BASE_URL}/sitemap.html">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:980px; margin:0 auto; padding:24px; line-height:1.7; }}
        a {{ color:#2563eb; text-decoration:none; }}
        a:hover {{ text-decoration:underline; }}
        ul {{ columns: 2; column-gap: 28px; padding-left: 18px; }}
        @media (max-width: 700px) {{ ul {{ columns: 1; }} }}
    </style>
</head>
<body>
    <p><a href="index.html">&larr; Home</a> &bull; <a href="archive.html">Monthly Archive</a> &bull; <a href="sitemap.xml">XML Sitemap</a></p>
    <h1>🗺️ Complete Article Directory ({len(links_html)} Latest Links)</h1>
    <ul>{''.join(links_html)}</ul>
</body>
</html>"""
    out_path = os.path.join(OUTPUT_DIR, "sitemap.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_doc)
    return out_path


def build_prev_next_navigation_html(idx, rows, is_inside_subdir=True):
    """5. Membuat navigasi berantai Previous / Next agar bot crawler merayapi seluruh artikel tanpa dead-end."""
    prev_html = ""
    next_html = ""
    if idx > 0:
        n_id, n_title = rows[idx - 1][0], rows[idx - 1][1]
        n_href = create_slug(n_title, n_id) if is_inside_subdir else get_article_rel_url(n_title, n_id)
        next_html = f'<a href="{n_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">&larr; Newer: #{n_id}. {escape_html_text(n_title[:55])}</a>'
    if idx + 1 < len(rows):
        p_id, p_title = rows[idx + 1][0], rows[idx + 1][1]
        p_href = create_slug(p_title, p_id) if is_inside_subdir else get_article_rel_url(p_title, p_id)
        prev_html = f'<a href="{p_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">Older: #{p_id}. {escape_html_text(p_title[:55])} &rarr;</a>'
    if not prev_html and not next_html:
        return ""
    return f"""
    <nav aria-label="Article navigation" style="display:flex;justify-content:space-between;flex-wrap:wrap;gap:12px;margin-top:22px;padding:14px;background:var(--bg-color,#f8fafc);border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div>{next_html}</div>
        <div>{prev_html}</div>
    </nav>
    """


def generate_fresh_links_widget(rows, limit=15, is_inside_subdir=True):
    """6. Menghasilkan blok Freshly Published Posts untuk memberi internal link langsung ke artikel baru."""
    latest = list(rows)[:limit]
    if not latest:
        return ""
    items = []
    for r in latest:
        aid, judul = r[0], r[1]
        href = create_slug(judul, aid) if is_inside_subdir else get_article_rel_url(judul, aid)
        items.append(
            f'<li style="margin-bottom:5px;"><a href="{href}" style="color:var(--primary,#2563eb);text-decoration:none;">🆕 #{aid}. {escape_html_text(judul)}</a></li>'
        )
    return f"""
    <div style="margin-top:22px;padding:14px 16px;border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div style="font-weight:700;margin-bottom:8px;color:var(--text-main,#1e293b);">⚡ Freshly Published Articles</div>
        <ul style="margin:0;padding-left:18px;">{''.join(items)}</ul>
    </div>
    """


def generate_indexnow_key_file(indexnow_key=None):
    """7. Membuat file verifikasi <INDEXNOW_KEY>.txt di root situs agar ping IndexNow Bing/Yandex otomatis tervalidasi."""
    key = (indexnow_key or os.environ.get("INDEXNOW_KEY", "")).strip()
    if not key:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    key_path = os.path.join(OUTPUT_DIR, f"{key}.txt")
    with open(key_path, "w", encoding="utf-8") as f:
        f.write(key)
    return key_path


def generate_llms_txt(rows, limit=200):
    """8. Membuat llms.txt standar di root situs untuk pengindeksan cepat oleh AI Search (Perplexity/ChatGPT/AI Overviews)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    lines = [
        "# Global News Desk - Interactive News Portal",
        f"> Hourly curated English technology, hardware, EV, gadgets, and business news directory ({BASE_URL}).",
        "",
        "## Core Endpoints",
        f"- [Home Catalog]({BASE_URL}/index.html): Latest interactive news catalog",
        f"- [HTML Sitemap]({BASE_URL}/sitemap.html): Full flat directory of articles",
        f"- [XML Sitemap]({BASE_URL}/sitemapindex.xml): Master sitemap index",
        f"- [News Sitemap]({BASE_URL}/news-sitemap.xml): Last 1 hour / latest news feed",
        f"- [RSS Feed]({BASE_URL}/feed.xml): Main RSS 2.0 syndication",
        f"- [JSON Feed]({BASE_URL}/feed.json): JSON Feed 1.1 endpoint",
        "",
        "## Latest Articles",
    ]
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        abs_url = get_article_abs_url(judul, aid)
        date_part = f" ({format_iso_local(tgl)})" if tgl else ""
        lines.append(f"- [{judul}]({abs_url}){date_part}")

    out_path = os.path.join(OUTPUT_DIR, "llms.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return out_path


def ensure_seo_index_meta_tags(html_content, canonical_url):
    """9. Memastikan tag meta robots max-image-preview:large & canonical terpasang untuk mempercepat rich indexing."""
    if not html_content:
        return html_content
    robots_tag = '<meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1">'
    if 'name="robots"' not in html_content and "</head>" in html_content:
        html_content = html_content.replace("</head>", f"    {robots_tag}\n</head>", 1)
    if 'rel="canonical"' not in html_content and canonical_url and "</head>" in html_content:
        html_content = html_content.replace("</head>", f'    <link rel="canonical" href="{escape_html_text(canonical_url)}">\n</head>', 1)
    return html_content


def build_pillar_topic_hubs(rows, min_articles=5, max_hubs=25):
    """10. Membuat halaman Topic Hub (/topic-<slug>.html) untuk klaster kata kunci populer agar cepat meraih topical authority."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    kw_to_rows = defaultdict(list)
    for row in rows:
        words = set(re.findall(r'\b[a-z]{4,}\b', str(row[1]).lower()))
        for w in words:
            if w not in STOP_WORDS:
                kw_to_rows[w].append(row)

    eligible = sorted(
        [(kw, items) for kw, items in kw_to_rows.items() if len(items) >= min_articles],
        key=lambda x: len(x[1]),
        reverse=True,
    )[:max_hubs]

    hub_urls = []
    for kw, items in eligible:
        slug = re.sub(r'[^a-z0-9]+', '-', kw.lower()).strip('-')
        filename = f"topic-{slug}.html"
        filepath = os.path.join(OUTPUT_DIR, filename)
        hub_url = f"{BASE_URL}/{filename}"
        hub_urls.append(hub_url)

        list_items = []
        for r in items[:150]:
            aid, judul, _, _, tgl, _, link = r
            rel_url = get_article_rel_url(judul, aid)
            src_name = extract_source_domain(link)
            tgl_label, rel_age, _ = format_relative_age(tgl)
            rel_suffix = f" ({rel_age})" if rel_age else ""
            list_items.append(
                f'<li style="margin-bottom:8px;"><a href="{rel_url}" style="color:#2563eb;text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a> '
                f'<span style="color:#64748b;font-size:12px;">({escape_html_text(src_name)} &bull; {escape_html_text(tgl_label + rel_suffix)})</span></li>'
            )

        hub_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Topic Hub: {escape_html_text(kw.title())} ({len(items)} Articles) | Global News Desk</title>
    <meta name="description" content="Complete coverage and latest English news updates about {escape_html_text(kw)}.">
    <meta name="robots" content="index, follow, max-image-preview:large">
    <link rel="canonical" href="{hub_url}">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}
    </style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="sitemap.html" style="color:#2563eb;text-decoration:none;">All Topics &amp; Links</a></p>
    <h1>🏷️ Topic Cluster: {escape_html_text(kw.title())}</h1>
    <p style="color:#64748b;">Showing {len(list_items)} curated English articles covering <strong>{escape_html_text(kw)}</strong>.</p>
    <ul style="padding-left:20px;">{''.join(list_items)}</ul>
</body>
</html>"""
        hub_html = apply_shared_page_theme_and_footer(hub_html)
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(hub_html)

    return hub_urls


# --- 10 FUNGSI TAMBAHAN UNTUK MEMPERCEPAT INDEXING GOOGLE ---

def is_thin_content(html_content, min_words=250):
    """1. Mendeteksi artikel terlalu pendek (<250 kata) agar tidak merusak reputasi domain."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    return len(plain.split()) < min_words


def apply_noindex_for_thin_pages(html_content, word_count, min_words=250):
    """2. Pasang 'noindex, follow' pada halaman tipis agar link tetap dirayapi tanpa menurunkan skor SEO."""
    if word_count >= min_words:
        return html_content
    if 'name="robots"' in html_content:
        return re.sub(
            r'<meta\s+name="robots"\s+content="[^"]*"\s*/?>',
            '<meta name="robots" content="noindex, follow">',
            html_content,
            count=1,
            flags=re.IGNORECASE,
        )
    return html_content.replace("</head>", '    <meta name="robots" content="noindex, follow">\n</head>', 1)


def inject_websub_hub_into_rss(rss_xml, feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Menyisipkan atom:link rel='hub' ke feed.xml agar ping WebSub Google valid secara spesifikasi."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    if 'xmlns:atom=' not in rss_xml:
        rss_xml = rss_xml.replace('<rss version="2.0">', '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">', 1)
    hub_tags = (
        f'    <atom:link rel="hub" href="{xml_escape(hub_url)}"/>\n'
        f'    <atom:link rel="self" type="application/rss+xml" href="{xml_escape(target_feed)}"/>\n'
    )
    if 'rel="hub"' not in rss_xml and "<channel>" in rss_xml:
        rss_xml = rss_xml.replace("<channel>", f"<channel>\n{hub_tags}", 1)
    return rss_xml


def generate_article_breadcrumb_jsonld(title, category, abs_url):
    """4. Menambahkan JSON-LD BreadcrumbList khusus di setiap halaman artikel tunggal."""
    cat_url = f"{BASE_URL}/{get_category_filename(category)}"
    schema = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": category, "item": cat_url},
            {"@type": "ListItem", "position": 3, "name": str(title)[:110], "item": abs_url},
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_faq_schema_jsonld(title, html_content):
    """5. Membuat JSON-LD FAQPage dari 2-3 kalimat kunci artikel untuk memperkaya rich result."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    paras = [p.get_text(" ", strip=True) for p in soup.find_all("p") if len(p.get_text(strip=True)) > 60]
    if len(paras) < 2:
        return ""
    faq_schema = {
        "@context": "https://schema.org",
        "@type": "FAQPage",
        "mainEntity": [
            {
                "@type": "Question",
                "name": f"What is the main update regarding {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[0][:300]},
            },
            {
                "@type": "Question",
                "name": f"What are the key details about {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[1][:300]},
            },
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(faq_schema, ensure_ascii=False)}</script>'


def generate_eeat_trust_pages():
    """6. Membuat about.html & editorial-policy.html sebagai sinyal kepercayaan (E-E-A-T) untuk Google."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    pages = {
        "about.html": (
            "About Global News Desk",
            "Global News Desk curates and summarizes hourly English technology, hardware, EV, and business updates from reputable public sources."
        ),
        "editorial-policy.html": (
            "Editorial Policy & Corrections",
            "Every summary links back to the original publisher. Contact our editorial team for attribution updates or content corrections."
        ),
    }
    created_urls = []
    for fname, (heading, body_text) in pages.items():
        url = f"{BASE_URL}/{fname}"
        created_urls.append(url)
        doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{heading} | Interactive News Portal</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{url}">
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>{heading}</h1>
    <p>{body_text}</p>
</body>
</html>"""
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(doc)
    return created_urls


def append_extra_urls_to_sitemap(extra_urls, sitemap_filename="sitemap.xml"):
    """7. Memasukkan URL topic-*.html & halaman E-E-A-T ke sitemap.xml agar tidak terlewat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not extra_urls or not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        xml_text = f.read()
    now_iso = format_iso_local(now_local())
    added = []
    for u in extra_urls:
        if u and u not in xml_text:
            added.append(f'  <url><loc>{xml_escape(u)}</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.7</priority></url>')
    if not added:
        return 0
    xml_text = xml_text.replace("</urlset>", "\n".join(added) + "\n</urlset>", 1)
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(xml_text)
    return len(added)


def generate_accurate_article_lastmod(tanggal_update, tanggal_publish):
    """8. Mengambil timestamp W3C Datetime penuh asli artikel (termasuk jam & timezone) untuk <lastmod> sitemap."""
    raw = tanggal_update or tanggal_publish
    dt = parse_to_utc(raw)
    if dt is not None:
        return dt.astimezone(LOCAL_TZ).isoformat(timespec="seconds")
    return format_iso_local(now_local())


def generate_firebase_headers_config(output_path="firebase_seo_headers_snippet.json"):
    """9. Membuat snippet header cache pendek (15 menit) & X-Robots-Tag untuk Firebase Hosting agar update per jam cepat terbaca."""
    config = {
        "hosting": {
            "cleanUrls": True,
            "trailingSlash": False,
            "headers": [
                {
                    "source": "**/*.html",
                    "headers": [
                        {"key": "Cache-Control", "value": "public, max-age=900, must-revalidate"},
                        {"key": "X-Robots-Tag", "value": "index, follow, max-image-preview:large"}
                    ]
                },
                {
                    "source": "**/{sitemap*.xml,feed.xml,atom.xml,robots.txt}",
                    "headers": [{"key": "Cache-Control", "value": "public, max-age=300"}]
                }
            ]
        }
    }
    out = os.path.join(OUTPUT_DIR, output_path)
    with open(out, "w", encoding="utf-8") as f:
        json.dump(config, f, indent=2)
    return out


def ping_google_indexing_api(urls, service_account_file=None):
    """10. Mengirim URL terbaru ke Google Indexing API v3 (butuh GOOGLE_INDEXING_SA_JSON atau file service account)."""
    sa_path = service_account_file or os.environ.get("GOOGLE_INDEXING_SA_JSON", "").strip()
    if not sa_path or not os.path.exists(sa_path) or not urls:
        return 0
    try:
        from google.oauth2 import service_account
        from google.auth.transport.requests import Request as GoogleAuthRequest

        creds = service_account.Credentials.from_service_account_file(
            sa_path, scopes=["https://www.googleapis.com/auth/indexing"]
        )
        creds.refresh(GoogleAuthRequest())
        headers = {"Authorization": f"Bearer {creds.token}", "Content-Type": "application/json"}
        sent = 0
        for u in deduplicate_urls_preserve_order(list(urls))[:100]:
            r = requests.post(
                "https://indexing.googleapis.com/v3/urlNotifications:publish",
                headers=headers,
                json={"url": u, "type": "URL_UPDATED"},
                timeout=8,
            )
            if r.status_code == 200:
                sent += 1
        return sent
    except Exception:
        return 0


# --- 10 FUNGSI TAMBAHAN CORE WEB VITALS, E-E-A-T & GOOGLE SEO ---

def defer_non_critical_scripts(html_content):
    """1. Menambahkan atribut defer pada script library eksternal berat agar tidak memblokir render awal (LCP)."""
    if not html_content:
        return html_content
    return re.sub(
        r'<script\s+src="(https://cdnjs\.cloudflare\.com/[^"]+)"(\s*)></script>',
        r'<script src="\1" defer></script>',
        html_content,
    )


def add_image_dimensions_and_decoding(html_content):
    """2. Menambahkan decoding='async' pada tag <img> untuk mengurangi blocking decode & meningkatkan skor PageSpeed."""
    if not html_content:
        return html_content
    return re.sub(
        r'<img(?![^>]*\bdecoding=)([^>]*)>',
        r'<img decoding="async"\1>',
        html_content,
    )


def generate_website_searchaction_jsonld():
    """3. Membuat JSON-LD WebSite + SearchAction di halaman utama agar Google memahami struktur pencarian situs."""
    schema = {
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": "Global News Desk - Interactive News Portal",
        "url": f"{BASE_URL}/",
        "inLanguage": "en",
        "potentialAction": {
            "@type": "SearchAction",
            "target": f"{BASE_URL}/index.html?q={{search_term_string}}",
            "query-input": "required name=search_term_string",
        },
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_organization_jsonld():
    """4. Membuat JSON-LD NewsMediaOrganization + publishingPrinciples untuk memperkuat sinyal E-E-A-T Google."""
    schema = {
        "@context": "https://schema.org",
        "@type": "NewsMediaOrganization",
        "name": "Global News Desk",
        "url": f"{BASE_URL}/",
        "logo": f"{BASE_URL}/favicon.ico",
        "publishingPrinciples": f"{BASE_URL}/editorial-policy.html",
        "about": f"{BASE_URL}/about.html",
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def inject_prev_next_pagination_links(html_content, page_num, total_pages):
    """5. Menambahkan canonical, rel=prev/next, dan robots index, follow pada semua halaman termasuk page2+."""
    if not html_content or "</head>" not in html_content:
        return html_content
    curr_file = "index.html" if page_num == 1 else f"page{page_num}.html"
    tags = [
        f'<link rel="canonical" href="{BASE_URL}/{curr_file}">',
        '<meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1">',
    ]
    if page_num > 1:
        prev_file = "index.html" if page_num == 2 else f"page{page_num - 1}.html"
        tags.append(f'<link rel="prev" href="{BASE_URL}/{prev_file}">')
    if page_num < total_pages:
        tags.append(f'<link rel="next" href="{BASE_URL}/page{page_num + 1}.html">')
    return html_content.replace("</head>", "    " + "\n    ".join(tags) + "\n</head>", 1)


def strip_excessive_ads_from_short_articles(html_content, word_count, min_words_for_two_ads=500):
    """6. Menghapus blok iklan kedua pada artikel di bawah 500 kata agar rasio iklan vs konten tetap sehat."""
    if not html_content or word_count >= min_words_for_two_ads:
        return html_content
    marker = "upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"
    if html_content.count(marker) <= 1:
        return html_content
    parts = html_content.rsplit(ADSTERRA_CODE, 1)
    return "".join(parts) if len(parts) == 2 else html_content


def generate_entity_and_topic_meta_tags(category, tanggal_publish, tanggal_update):
    """7. Menambahkan meta OpenGraph article:section & timestamp agar parser Google Discover lebih akurat."""
    pub = escape_html_text(format_iso_local(tanggal_publish) if tanggal_publish else format_iso_local())
    mod = escape_html_text(format_iso_local(tanggal_update or tanggal_publish) if (tanggal_update or tanggal_publish) else format_iso_local())
    cat = escape_html_text(category or "General")
    return (
        f'<meta property="article:section" content="{cat}">\n'
        f'    <meta property="article:published_time" content="{pub}">\n'
        f'    <meta property="article:modified_time" content="{mod}">'
    )


def build_contextual_internal_anchors(html_content, current_id, current_title, all_rows, related_index=None, max_links=2):
    """8. Menyisipkan tautan internal kontekstual 'Read also' di dalam isi artikel untuk memperkuat relevansi topik."""
    if not html_content or "Read also:" in html_content:
        return html_content
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index
    cur_words = row_words.get(current_id) or set()
    overlap = Counter()
    for w in cur_words:
        for cid in inverted.get(w, ()):
            if cid != current_id:
                overlap[cid] += 1
    top_ids = [cid for cid, _ in overlap.most_common(max_links)]
    if not top_ids:
        return html_content
    links_li = "".join(
        f'<li><a href="{create_slug(row_titles[cid], cid)}" style="color:var(--primary,#2563eb);font-weight:600;text-decoration:none;">'
        f'{escape_html_text(row_titles[cid])}</a></li>'
        for cid in top_ids if cid in row_titles
    )
    box = (
        '<div style="margin:16px 0;padding:12px 16px;background:rgba(37,99,235,0.05);border-left:3px solid #2563eb;border-radius:6px;font-size:14px;">'
        f'<strong>📌 Read also:</strong><ul style="margin:6px 0 0 0;padding-left:18px;">{links_li}</ul></div>'
    )
    target = '<p style="margin-top: 25px;">'
    if target in html_content:
        return html_content.replace(target, box + "\n" + target, 1)
    return html_content + box


def validate_sitemap_urls_limit(sitemap_filename="sitemap.xml", max_urls=45000):
    """9. Memastikan jumlah URL di sitemap.xml tidak melewati batas standar Google (50.000 URL)."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    urls = re.findall(r"<url>.*?</url>", content, flags=re.DOTALL)
    if len(urls) <= max_urls:
        return len(urls)
    trimmed = "\n".join(urls[:max_urls])
    new_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{trimmed}\n</urlset>\n"
    )
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(new_xml)
    return max_urls


def generate_security_and_ads_txt_files():
    """10. Membuat .well-known/security.txt dan ads.txt standar untuk kredibilitas teknis domain."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    well_known = os.path.join(OUTPUT_DIR, ".well-known")
    os.makedirs(well_known, exist_ok=True)
    expires = (now_utc() + timedelta(days=365)).strftime("%Y-%m-%dT00:00:00Z")
    sec_txt = (
        f"Contact: mailto:admin@{urlparse(BASE_URL).netloc or 'example.com'}\n"
        f"Expires: {expires}\n"
        f"Canonical: {BASE_URL}/.well-known/security.txt\n"
    )
    with open(os.path.join(well_known, "security.txt"), "w", encoding="utf-8") as f:
        f.write(sec_txt)
    ads_path = os.path.join(OUTPUT_DIR, "ads.txt")
    if not os.path.exists(ads_path):
        with open(ads_path, "w", encoding="utf-8") as f:
            f.write("# Authorized Digital Sellers\n")
    return ads_path


# --- 10 FUNGSI TAMBAHAN: PERFORMA, SITEMAP ACCURACY & GITHUB PAGES ---

def load_existing_links_set(db_path=DB_PATH):
    """1. Memuat seluruh URL artikel yang sudah ada di SQLite ke set() sekali di awal agar cek duplikat O(1)."""
    if not os.path.exists(db_path):
        return set()
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT link FROM artikel WHERE link IS NOT NULL")
        links = {row[0] for row in cur.fetchall() if row[0]}
        conn.close()
        return links
    except Exception:
        return set()


def filter_recent_feed_entries(entries, max_entries_per_feed=15):
    """2. Membatasi jumlah item yang diproses per RSS feed agar 1 feed raksasa tidak menahan thread worker."""
    return list(entries or [])[:max(1, int(max_entries_per_feed))]


def apply_shared_page_theme_and_footer(html_content):
    """3. Menambahkan dukungan Dark Mode (localStorage) & footer navigasi E-E-A-T ke halaman kategori/arsip/topik."""
    if not html_content or "</body>" not in html_content:
        return html_content
    footer_and_theme = """
    <footer style="margin-top:32px; padding-top:16px; border-top:1px solid #cbd5e1; font-size:13px; color:#64748b; display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
        <span>&copy; Global News Desk</span>
        <span style="display:flex; gap:14px; flex-wrap:wrap;">
            <a href="index.html" style="color:#2563eb; text-decoration:none;">Home</a>
            <a href="about.html" style="color:#2563eb; text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:#2563eb; text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:#2563eb; text-decoration:none;">Sitemap</a>
            <a href="feed.xml" style="color:#2563eb; text-decoration:none;">RSS</a>
        </span>
    </footer>
    <script>
        (function() {
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {
                document.body.style.background = '#0f172a';
                document.body.style.color = '#f1f5f9';
            }
        })();
    </script>
</body>"""
    return footer_and_theme.join(html_content.rsplit("</body>", 1))


def generate_default_favicon_ico():
    """4. Membuat file favicon.ico 1x1 valid jika belum ada agar JSON-LD & manifest.json tidak menghasilkan 404."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    ico_path = os.path.join(OUTPUT_DIR, "favicon.ico")
    if os.path.exists(ico_path) and os.path.getsize(ico_path) > 0:
        return ico_path
    ico_bytes = (
        b"\x00\x00\x01\x00\x01\x00\x01\x01\x00\x00\x01\x00\x20\x00"
        b"\x30\x00\x00\x00\x16\x00\x00\x00\x28\x00\x00\x00\x01\x00"
        b"\x00\x00\x02\x00\x00\x00\x01\x00\x20\x00\x00\x00\x00\x00"
        b"\x04\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00"
        b"\x00\x00\x00\x00\x00\x00\xeb\x63\x25\xff\x00\x00\x00\x00"
    )
    with open(ico_path, "wb") as f:
        f.write(ico_bytes)
    return ico_path


def generate_nojekyll_and_cache_headers():
    """5. Membuat .nojekyll (agar GitHub Pages melayani .well-known/ & build lebih cepat) dan _headers standar."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    nojekyll_path = os.path.join(OUTPUT_DIR, ".nojekyll")
    if not os.path.exists(nojekyll_path):
        with open(nojekyll_path, "w", encoding="utf-8") as f:
            f.write("")
    headers_path = os.path.join(OUTPUT_DIR, "_headers")
    headers_content = (
        "/*.html\n"
        "  Cache-Control: public, max-age=900, must-revalidate\n"
        "  X-Robots-Tag: index, follow, max-image-preview:large\n"
        "/sitemap*.xml\n"
        "  Cache-Control: public, max-age=300\n"
    )
    with open(headers_path, "w", encoding="utf-8") as f:
        f.write(headers_content)
    return nojekyll_path


def estimate_article_uniqueness_score(original_text, spun_text):
    """6. Menghitung persentase perbedaan kata antara teks sumber dan hasil parafrase (0-100%)."""
    words_a = set(re.findall(r"\b[a-z0-9]{3,}\b", str(original_text or "").lower()))
    words_b = set(re.findall(r"\b[a-z0-9]{3,}\b", str(spun_text or "").lower()))
    if not words_a or not words_b:
        return 0.0
    jaccard = len(words_a & words_b) / len(words_a | words_b)
    return round((1.0 - jaccard) * 100, 2)


def build_rss_entry_summary_fallback_guard(html_content):
    """7. Membersihkan paragraf boilerplate newsletter/cookie/iklan sisa scraping sebelum disimpan."""
    if not html_content:
        return ""
    spam_markers = (
        "subscribe to our newsletter",
        "sign up for our",
        "accept all cookies",
        "advertisement",
        "continue reading below",
        "read more:",
    )
    soup = BeautifulSoup(str(html_content), "html.parser")
    for p in soup.find_all("p"):
        txt_lower = p.get_text(" ", strip=True).lower()
        if any(m in txt_lower for m in spam_markers) and len(txt_lower) < 180:
            p.decompose()
    return str(soup)


def generate_atom_feed(rows, limit=30):
    """8. Membuat atom.xml berstandar Atom 1.0 dengan timestamp UTC akurat sebagai pelengkap feed.xml dan feed.json."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_iso = format_iso_utc_z(now_utc())
    entries = []
    for row in list(rows)[:limit]:
        aid, judul, konten, _, tgl_pub, tgl_upd, _ = row
        abs_url = xml_escape(get_article_abs_url(judul, aid))
        summary = xml_escape(BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)[:280])
        upd_iso = format_iso_utc_z(tgl_upd or tgl_pub)
        entries.append(
            f"  <entry>\n"
            f"    <title>{xml_escape(judul)}</title>\n"
            f"    <link href=\"{abs_url}\"/>\n"
            f"    <id>{abs_url}</id>\n"
            f"    <updated>{upd_iso}</updated>\n"
            f"    <summary>{summary}...</summary>\n"
            f"  </entry>"
        )
    atom_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom" xml:lang="en">\n'
        '  <title>Global News Desk - Atom Feed</title>\n'
        f'  <link href="{xml_escape(BASE_URL)}/atom.xml" rel="self"/>\n'
        f'  <link href="{xml_escape(BASE_URL)}/"/>\n'
        f'  <updated>{now_iso}</updated>\n'
        f'  <id>{xml_escape(BASE_URL)}/</id>\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</feed>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "atom.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(atom_xml)
    return out_path


def remove_noindex_urls_from_sitemap(sitemap_filename="sitemap.xml"):
    """9. Menghapus URL page2.html, page3.html, dst. (yang berstatus noindex) dari sitemap.xml agar bebas warning GSC."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    cleaned, count = re.subn(r"\s*<url><loc>[^<]*/page\d+\.html</loc>.*?</url>", "", content)
    if count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(cleaned)
    return count


def sync_lastmod_dates_in_sitemap(rows, sitemap_filename="sitemap.xml"):
    """10. Mengganti <lastmod> tiap artikel & homepage di sitemap.xml dengan timestamp lengkap agar sinyal freshness akurat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not rows or not os.path.exists(sitemap_path):
        return 0
    now_iso = format_iso_local(now_local())
    url_to_date = {
        f"{BASE_URL}/": now_iso,
        f"{BASE_URL}/index.html": now_iso,
        f"{BASE_URL}/feed.xml": now_iso,
        f"{BASE_URL}/archive.html": now_iso,
    }
    for row in rows:
        aid, judul, _, _, tgl_pub, tgl_upd, _ = row
        url_to_date[get_article_abs_url(judul, aid)] = generate_accurate_article_lastmod(tgl_upd, tgl_pub)
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()

    updated_count = 0

    def _replace_lastmod(match):
        nonlocal updated_count
        loc = match.group(1)
        real_date = url_to_date.get(loc)
        if real_date:
            updated_count += 1
            return f"<url><loc>{loc}</loc><lastmod>{real_date}</lastmod>"
        return match.group(0)

    new_content = re.sub(r"<url><loc>([^<]+)</loc><lastmod>[^<]+</lastmod>", _replace_lastmod, content)
    if updated_count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(new_content)
    return updated_count


# --- 10 FUNGSI TAMBAHAN: ARTIKEL PANJANG BERKUALITAS, SOCIAL SEO & REPO HEALTH ---

def has_minimum_paragraph_structure(html_content, min_paragraphs=4):
    """1. Memastikan artikel memiliki minimal N paragraf utuh agar bukan 1 blok teks padat."""
    if not html_content:
        return False
    soup = BeautifulSoup(str(html_content), "html.parser")
    valid_paras = [p for p in soup.find_all("p") if len(p.get_text(" ", strip=True)) >= 40]
    return len(valid_paras) >= int(min_paragraphs)


def filter_non_english_gibberish(html_content, min_ascii_ratio=0.80, min_en_stopword_ratio=0.06):
    """2. Memastikan teks bersih (ASCII >= 80%) dan benar-benar berbahasa Inggris (bukan Indonesia/Spanyol/Prancis/Jerman)."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    if len(plain) < 50:
        return False
    ascii_chars = sum(1 for ch in plain if 32 <= ord(ch) <= 126)
    if (ascii_chars / len(plain)) < min_ascii_ratio:
        return False
    words = re.findall(r"\b[a-z]+\b", plain.lower())
    if len(words) < 30:
        return False
    en_hits = sum(1 for w in words if w in ENGLISH_DISTINCTIVE_STOPWORDS)
    return (en_hits / len(words)) >= min_en_stopword_ratio


def calculate_reading_engagement_score(word_count, paragraph_count=4, has_image=True):
    """3. Menghitung skor kelayakan konten (0-100) untuk prioritas & evaluasi kualitas artikel."""
    score = min(50, int(word_count // 15))
    score += min(30, int(paragraph_count) * 5)
    if has_image:
        score += 20
    return min(100, score)


def deduplicate_urls_preserve_order(urls):
    """4. Menghapus duplikat URL sambil mempertahankan urutan asli."""
    seen = set()
    result = []
    for u in urls or []:
        if u and u not in seen:
            seen.add(u)
            result.append(u)
    return result


def generate_social_meta_twitter_cards(html_content, safe_title, clean_desc, img_thumb):
    """5. Menambahkan meta Twitter/X Card (summary_large_image) ke halaman artikel."""
    if not html_content or 'name="twitter:card"' in html_content or "</head>" not in html_content:
        return html_content
    tags = (
        '    <meta name="twitter:card" content="summary_large_image">\n'
        f'    <meta name="twitter:title" content="{safe_title}">\n'
        f'    <meta name="twitter:description" content="{clean_desc}">\n'
        f'    <meta name="twitter:image" content="{img_thumb}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_pre_connect_hints(html_content):
    """6. Menambahkan preconnect & dns-prefetch untuk mempercepat resolusi domain eksternal di browser."""
    if not html_content or 'rel="preconnect"' in html_content or "</head>" not in html_content:
        return html_content
    hints = (
        '    <link rel="preconnect" href="https://cdnjs.cloudflare.com" crossorigin>\n'
        '    <link rel="dns-prefetch" href="https://cdnjs.cloudflare.com">\n'
    )
    return html_content.replace("</head>", hints + "</head>", 1)


def generate_security_headers_meta(html_content):
    """7. Menambahkan meta referrer & X-Content-Type-Options untuk meningkatkan skor Best Practices Lighthouse."""
    if not html_content or 'name="referrer"' in html_content or "</head>" not in html_content:
        return html_content
    sec_meta = (
        '    <meta name="referrer" content="strict-origin-when-cross-origin">\n'
        '    <meta http-equiv="X-Content-Type-Options" content="nosniff">\n'
    )
    return html_content.replace("</head>", sec_meta + "</head>", 1)


def enforce_repo_total_size_budget(max_total_mb=450):
    """8. Membersihkan file sementara (.tmp/.bak) dan menghitung total ukuran output agar repo tetap aman di GitHub."""
    total_bytes = 0
    for root, dirs, files in os.walk(OUTPUT_DIR):
        if ".git" in dirs:
            dirs.remove(".git")
        for fname in files:
            fpath = os.path.join(root, fname)
            if fname.endswith((".tmp", ".bak", ".pyc")):
                try:
                    os.remove(fpath)
                    continue
                except Exception:
                    pass
            try:
                total_bytes += os.path.getsize(fpath)
            except Exception:
                pass
    total_mb = round(total_bytes / (1024 * 1024), 2)
    if total_mb > max_total_mb:
        print(f"⚠️ Peringatan ukuran repo: {total_mb} MB (di atas target {max_total_mb} MB).")
    return total_mb


def build_rss_health_summary_json(total_feeds, new_articles, duplicates, dead_log_path="dead_feeds.log"):
    """9. Menyimpan ringkasan kesehatan RSS ke rss_health.json untuk pemantauan rutin."""
    dead_count = 0
    if os.path.exists(dead_log_path):
        try:
            with open(dead_log_path, "r", encoding="utf-8") as f:
                dead_count = sum(1 for _ in f)
        except Exception:
            dead_count = 0
    payload = {
        "updated_at": format_iso_local(now_local()),
        "total_feeds": int(total_feeds),
        "new_articles": int(new_articles),
        "duplicates": int(duplicates),
        "recent_dead_feed_entries": dead_count,
    }
    out_path = os.path.join(OUTPUT_DIR, "rss_health.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return out_path


def purge_duplicate_articles_in_db(db_path=DB_PATH):
    """10. Menghapus duplikat judul persis (case-insensitive) yang mungkin tersimpan di SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT id, LOWER(TRIM(judul)) FROM artikel ORDER BY id DESC")
        rows = cur.fetchall()
        seen = set()
        dup_ids = []
        for aid, norm_title in rows:
            if norm_title in seen:
                dup_ids.append(aid)
            else:
                seen.add(norm_title)
        if dup_ids:
            cur.executemany("DELETE FROM artikel WHERE id = ?", [(i,) for i in dup_ids])
            conn.commit()
        conn.close()
        return len(dup_ids)
    except Exception:
        return 0


# --- 20 FUNGSI TAMBAHAN: ADVANCED GOOGLE INDEXING, DISCOVER, STRUCTURED DATA & CRAWL BOOST ---

def generate_speakable_schema_jsonld(title, abs_url):
    """1. Menambahkan JSON-LD WebPage + SpeakableSpecification agar Google Assistant & AI Overviews menandai headline/ringkasan."""
    schema = {
        "@context": "https://schema.org",
        "@type": "WebPage",
        "name": str(title)[:110],
        "url": abs_url,
        "inLanguage": "en",
        "speakable": {
            "@type": "SpeakableSpecification",
            "cssSelector": ["h1", ".tldr-box", ".article-body p:first-of-type"],
        },
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_site_navigation_jsonld(categories):
    """2. Menambahkan JSON-LD SiteNavigationElement di beranda untuk membantu Google membentuk sitelinks kategori."""
    nav_elements = []
    for pos, cat in enumerate(categories or [], 1):
        nav_elements.append({
            "@type": "SiteNavigationElement",
            "position": pos,
            "name": cat,
            "url": f"{BASE_URL}/{get_category_filename(cat)}",
        })
    if not nav_elements:
        return ""
    schema = {
        "@context": "https://schema.org",
        "@graph": nav_elements,
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def inject_hreflang_and_locale_links(html_content, canonical_url):
    """3. Menambahkan <link rel='alternate' hreflang='en' / 'x-default'> agar Google mengenali target bahasa Inggris global."""
    if not html_content or not canonical_url or 'hreflang=' in html_content or "</head>" not in html_content:
        return html_content
    safe_url = escape_html_text(canonical_url)
    tags = (
        f'    <link rel="alternate" hreflang="en" href="{safe_url}">\n'
        f'    <link rel="alternate" hreflang="x-default" href="{safe_url}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_feed_discovery_links(html_content, is_inside_subdir=False):
    """4. Menambahkan link discovery Atom XML dan JSON Feed di <head> agar aggregator & bot lebih cepat menemukan update."""
    if not html_content or 'application/atom+xml' in html_content or "</head>" not in html_content:
        return html_content
    prefix = "../" if is_inside_subdir else ""
    tags = (
        f'    <link rel="alternate" type="application/atom+xml" title="Atom Feed" href="{prefix}atom.xml">\n'
        f'    <link rel="alternate" type="application/feed+json" title="JSON Feed" href="{prefix}feed.json">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_opengraph_site_and_image_tags(html_content, img_thumb, alt_text):
    """5. Menambahkan og:site_name, og:image:width/height, dan og:image:alt agar preview Google Discover & sosial optimal."""
    if not html_content or 'og:site_name' in html_content or "</head>" not in html_content:
        return html_content
    safe_alt = escape_html_text(str(alt_text or "Global News Desk")[:120])
    tags = (
        '    <meta property="og:site_name" content="Global News Desk">\n'
        f'    <meta property="og:image" content="{escape_html_text(img_thumb)}">\n'
        '    <meta property="og:image:width" content="1200">\n'
        '    <meta property="og:image:height" content="630">\n'
        f'    <meta property="og:image:alt" content="{safe_alt}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def enforce_external_links_rel_attributes(html_content, own_host=None):
    """6. Memastikan semua tautan eksternal di dalam isi artikel memakai rel='nofollow noopener noreferrer' & target='_blank'."""
    if not html_content:
        return html_content
    host = (own_host or urlparse(BASE_URL).netloc).lower()
    try:
        soup = BeautifulSoup(str(html_content), "html.parser")
        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            if href.startswith(("http://", "https://")):
                link_host = urlparse(href).netloc.lower()
                if link_host and link_host != host:
                    a["target"] = "_blank"
                    a["rel"] = ["nofollow", "noopener", "noreferrer"]
        return str(soup)
    except Exception:
        return html_content


def add_descriptive_image_alt_fallback(html_content, fallback_title):
    """7. Memastikan seluruh tag <img> di artikel punya atribut alt deskriptif untuk SEO Google Images."""
    if not html_content:
        return html_content
    safe_alt = escape_html_text(normalize_article_title(fallback_title)[:120])
    try:
        soup = BeautifulSoup(str(html_content), "html.parser")
        for img in soup.find_all("img"):
            if not (img.get("alt") or "").strip():
                img["alt"] = safe_alt
        return str(soup)
    except Exception:
        return html_content


def generate_reading_time_meta_tags(read_mins, author_name="Global News Desk Editor"):
    """8. Menambahkan meta author dan Twitter label waktu baca (twitter:label1/data1) untuk tampilan rich card."""
    mins_val = max(1, int(read_mins or 1))
    min_label = "min read" if mins_val == 1 else "mins read"
    safe_author = escape_html_text(author_name)
    return (
        f'<meta name="author" content="{safe_author}">\n'
        '    <meta name="twitter:label1" content="Reading time">\n'
        f'    <meta name="twitter:data1" content="{mins_val} {min_label}">'
    )


def build_tag_landing_pages(rows, min_articles=3, max_tags=20):
    """9. Membuat halaman tag statis (/tag-<slug>.html) untuk entitas berita populer agar long-tail keyword mudah terindeks."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    tag_to_rows = defaultdict(list)
    for row in rows:
        tokens = re.findall(r'\b[A-Z][a-zA-Z0-9]{2,}\b', str(row[1]))
        seen_in_title = set()
        for tok in tokens:
            tl = tok.lower()
            if tl not in STOP_WORDS and tl not in seen_in_title:
                seen_in_title.add(tl)
                tag_to_rows[tl].append(row)

    eligible = sorted(
        [(tag, items) for tag, items in tag_to_rows.items() if len(items) >= min_articles],
        key=lambda x: len(x[1]),
        reverse=True,
    )[:max_tags]

    tag_urls = []
    for tag, items in eligible:
        slug = re.sub(r'[^a-z0-9]+', '-', tag.lower()).strip('-')
        if not slug:
            continue
        filename = f"tag-{slug}.html"
        filepath = os.path.join(OUTPUT_DIR, filename)
        tag_url = f"{BASE_URL}/{filename}"
        tag_urls.append(tag_url)

        items_li = []
        for r in items[:120]:
            aid, judul, _, _, tgl, _, link = r
            rel_url = get_article_rel_url(judul, aid)
            src_name = extract_source_domain(link)
            tgl_label, rel_age, _ = format_relative_age(tgl)
            rel_suffix = f" ({rel_age})" if rel_age else ""
            items_li.append(
                f'<li style="margin-bottom:8px;"><a href="{rel_url}" style="color:#2563eb;text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a> '
                f'<span style="color:#64748b;font-size:12px;">({escape_html_text(src_name)} &bull; {escape_html_text(tgl_label + rel_suffix)})</span></li>'
            )

        tag_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>#{escape_html_text(tag.title())} News ({len(items)} Articles) | Global News Desk</title>
    <meta name="description" content="Latest hourly English news articles tagged with #{escape_html_text(tag)}.">
    <meta name="robots" content="index, follow, max-image-preview:large">
    <link rel="canonical" href="{tag_url}">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}
    </style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="today.html" style="color:#2563eb;text-decoration:none;">Today's Breaking News</a></p>
    <h1>🏷️ Tag: #{escape_html_text(tag.title())}</h1>
    <p style="color:#64748b;">Showing {len(items_li)} English articles tagged with <strong>#{escape_html_text(tag)}</strong>.</p>
    <ul style="padding-left:20px;">{''.join(items_li)}</ul>
</body>
</html>"""
        tag_html = apply_shared_page_theme_and_footer(tag_html)
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(tag_html)

    return tag_urls


def generate_daily_breaking_digest_page(rows):
    """10. Membuat halaman today.html khusus berita hari ini (atau 24 jam terakhir) untuk sinyal freshness maksimal."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    today_local_date = now_local().date()
    now_iso = format_iso_local(now_local())
    now_display = now_local().strftime("%d %b %Y, %H:%M")

    today_rows = [
        r for r in rows
        if (parse_to_utc(r[4]) and parse_to_utc(r[4]).astimezone(LOCAL_TZ).date() == today_local_date)
    ]
    if not today_rows:
        today_rows = list(rows)[:50]

    cards = []
    for r in today_rows[:150]:
        aid, judul, _, gambar, tgl_pub, _, link = r
        rel_url = get_article_rel_url(judul, aid)
        src_name = extract_source_domain(link)
        cat = detect_category(judul)
        tgl_label, rel_age, dt_attr = format_relative_age(tgl_pub)
        rel_suffix = f" ({rel_age})" if rel_age else ""
        cards.append(f"""
        <article style="background:#ffffff;border:1px solid #e2e8f0;border-radius:10px;padding:16px;margin-bottom:14px;">
            <div style="font-size:12px;color:#64748b;margin-bottom:6px;">
                <strong>{escape_html_text(cat)}</strong> &bull; 🌐 {escape_html_text(src_name)} &bull; 📅 <time datetime="{dt_attr or now_iso}">{escape_html_text(tgl_label + rel_suffix)}</time>
            </div>
            <h2 style="margin:0;font-size:18px;line-height:1.4;"><a href="{rel_url}" style="color:#1e293b;text-decoration:none;">#{aid}. {escape_html_text(judul)}</a></h2>
        </article>""")

    today_url = f"{BASE_URL}/today.html"
    schema_script = generate_news_schema(today_rows, today_url, page_title="Today's Breaking English News | Global News Desk")
    html_today = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Today's Breaking News ({now_display}) | Global News Desk</title>
    <meta name="description" content="Latest hourly English news published today ({now_display}). {len(today_rows)} breaking updates.">
    <meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1">
    <meta property="og:updated_time" content="{now_iso}">
    <link rel="canonical" href="{today_url}">
    {schema_script}
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:960px; margin:0 auto; padding:24px; line-height:1.6; }}
    </style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Portal Home</a> &bull; <a href="sitemap.html" style="color:#2563eb;text-decoration:none;">All Articles</a></p>
    <h1>⚡ Today's Hourly English News Digest</h1>
    <p style="color:#64748b;">Last updated: <time datetime="{now_iso}">{now_display}</time> &bull; {len(today_rows)} stories</p>
    {''.join(cards) if cards else '<p>No articles available yet today.</p>'}
</body>
</html>"""
    html_today = apply_shared_page_theme_and_footer(html_today)
    html_today = inject_hreflang_and_locale_links(html_today, today_url)
    out_path = os.path.join(OUTPUT_DIR, "today.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_today)
    return today_url


def generate_rss_xsl_stylesheet():
    """11. Membuat feed.xsl agar feed.xml tampil rapi dan dapat ditelusuri link-nya ketika dibuka di browser/crawler."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    xsl_content = """<?xml version="1.0" encoding="UTF-8"?>
<xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">
  <xsl:output method="html" encoding="UTF-8" indent="yes"/>
  <xsl:template match="/">
    <html lang="en">
      <head>
        <title><xsl:value-of select="/rss/channel/title"/> - RSS Feed</title>
        <style>
          body { font-family: 'Segoe UI', sans-serif; max-width: 860px; margin: 30px auto; padding: 0 20px; background: #f8fafc; color: #1e293b; line-height: 1.6; }
          .item { background: #fff; border: 1px solid #e2e8f0; border-radius: 10px; padding: 16px; margin-bottom: 14px; }
          a { color: #2563eb; text-decoration: none; font-weight: 700; }
        </style>
      </head>
      <body>
        <h1><xsl:value-of select="/rss/channel/title"/></h1>
        <p><xsl:value-of select="/rss/channel/description"/></p>
        <xsl:for-each select="/rss/channel/item">
          <div class="item">
            <a href="{link}"><xsl:value-of select="title"/></a>
            <div style="font-size:12px; color:#64748b; margin:6px 0;"><xsl:value-of select="pubDate"/></div>
            <p style="margin:0; font-size:14px;"><xsl:value-of select="description"/></p>
          </div>
        </xsl:for-each>
      </body>
    </html>
  </xsl:template>
</xsl:stylesheet>
"""
    out_path = os.path.join(OUTPUT_DIR, "feed.xsl")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xsl_content)
    return out_path


def split_large_sitemap_if_needed(sitemap_filename="sitemap.xml", max_per_file=10000):
    """12. Memecah sitemap.xml besar menjadi sitemap-1.xml, sitemap-2.xml, dst. agar Googlebot lebih cepat memprosesnya."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return [sitemap_filename]
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    urls = re.findall(r"<url>.*?</url>", content, flags=re.DOTALL)
    if len(urls) <= max_per_file:
        return [sitemap_filename]

    shard_files = []
    for idx in range(0, len(urls), max_per_file):
        part_num = (idx // max_per_file) + 1
        shard_name = f"sitemap-{part_num}.xml"
        shard_path = os.path.join(OUTPUT_DIR, shard_name)
        chunk_urls = "\n".join("  " + u.strip() for u in urls[idx : idx + max_per_file])
        xml_doc = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
            f"{chunk_urls}\n</urlset>\n"
        )
        with open(shard_path, "w", encoding="utf-8") as f:
            f.write(xml_doc)
        shard_files.append(shard_name)
    return shard_files


def generate_seo_audit_report_json(rows, single_article_urls, category_urls, hub_urls, tag_urls):
    """13. Membuat seo_audit.json untuk memantau kelengkapan sinyal SEO (Discover-ready, canonical, schema, jumlah URL)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    discover_ready = 0
    for r in rows:
        _, word_count, _ = calculate_read_time(r[2])
        if generate_google_discover_eligibility_check(r[1], word_count, validate_image_url(r[3])):
            discover_ready += 1

    audit = {
        "audited_at": format_iso_local(now_local()),
        "total_articles": len(rows),
        "discover_eligible_articles": discover_ready,
        "indexed_article_urls": len(single_article_urls or []),
        "category_hubs": len(category_urls or []),
        "topic_hubs": len(hub_urls or []),
        "tag_hubs": len(tag_urls or []),
        "has_index_html": os.path.exists(os.path.join(OUTPUT_DIR, "index.html")),
        "has_today_html": os.path.exists(os.path.join(OUTPUT_DIR, "today.html")),
        "has_news_sitemap": os.path.exists(os.path.join(OUTPUT_DIR, "news-sitemap.xml")),
    }
    out_path = os.path.join(OUTPUT_DIR, "seo_audit.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(audit, f, indent=2)
    return audit


def ping_websub_all_feeds(feed_filenames=None):
    """14. Mengirim sinyal WebSub/PubSubHubbub ke Google untuk feed utama, Atom feed, dan feed kategori."""
    targets = feed_filenames or ["feed.xml", "atom.xml"]
    success_count = 0
    for fname in targets[:10]:
        fpath = os.path.join(OUTPUT_DIR, fname)
        if os.path.exists(fpath):
            if ping_websub_hub(f"{BASE_URL}/{fname}"):
                success_count += 1
    return success_count


def build_internal_link_graph_boost(rows, top_n=8):
    """15. Menyisipkan blok tautan internal 'Trending & Connected Stories' di beranda untuk mencegah halaman yatim."""
    latest = list(rows)[:top_n]
    if not latest:
        return ""
    links_html = []
    for r in latest:
        aid, judul = r[0], r[1]
        rel_url = get_article_rel_url(judul, aid)
        cat = detect_category(judul)
        links_html.append(
            f'<li style="margin-bottom:6px;">'
            f'<span style="font-size:11px;font-weight:700;color:var(--primary);">[{escape_html_text(cat)}]</span> '
            f'<a href="{rel_url}" style="color:var(--text-main);text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a>'
            f'</li>'
        )
    return f"""
    <section aria-label="Trending Stories" style="background:var(--card-bg);border:1px solid var(--border);border-radius:12px;padding:20px;margin:24px 0;">
        <h2 style="margin:0 0 12px 0;font-size:18px;color:var(--text-main);">🔥 Trending &amp; Most Connected Stories</h2>
        <ul style="margin:0;padding-left:18px;columns:2;column-gap:24px;font-size:13px;">{''.join(links_html)}</ul>
    </section>
    """


def inject_canonical_self_reference_check(html_content, expected_url):
    """16. Memastikan hanya terdapat tepat satu tag <link rel='canonical'> valid pada tiap halaman HTML."""
    if not html_content or not expected_url or "</head>" not in html_content:
        return html_content
    cleaned = re.sub(r'\s*<link\s+[^>]*rel=["\']canonical["\'][^>]*>\s*', "\n", html_content, flags=re.IGNORECASE)
    canonical_tag = f'    <link rel="canonical" href="{escape_html_text(expected_url)}">\n'
    return cleaned.replace("</head>", canonical_tag + "</head>", 1)


def strip_duplicate_h1_in_article_body(html_content):
    """17. Mengubah tag <h1> liar dari hasil scraping menjadi <h2> agar halaman hanya memiliki 1 <h1> utama."""
    if not html_content or "<h1" not in html_content.lower():
        return html_content
    html_content = re.sub(r"<h1(\b[^>]*)>", r"<h2\1>", html_content, flags=re.IGNORECASE)
    html_content = re.sub(r"</h1>", "</h2>", html_content, flags=re.IGNORECASE)
    return html_content


def add_structured_table_wrapper_and_lazy_iframes(html_content):
    """18. Menambahkan loading='lazy' ke seluruh <img> dan <iframe> di body agar Core Web Vitals (LCP/CLS) lebih baik."""
    if not html_content:
        return html_content
    html_content = re.sub(
        r'<img(?![^>]*\bloading=)([^>]*)>',
        r'<img loading="lazy"\1>',
        html_content,
        flags=re.IGNORECASE,
    )
    html_content = re.sub(
        r'<iframe(?![^>]*\bloading=)([^>]*)>',
        r'<iframe loading="lazy"\1>',
        html_content,
        flags=re.IGNORECASE,
    )
    return html_content


def generate_google_discover_eligibility_check(title, word_count, img_url):
    """19. Mengevaluasi kelayakan artikel untuk Google Discover (judul bersih >= 15 karakter, >= 350 kata, gambar valid)."""
    clean_title = str(title or "").strip()
    has_real_img = bool(img_url) and img_url != DEFAULT_PLACEHOLDER_IMG and img_url.startswith(("http://", "https://"))
    return len(clean_title) >= 15 and int(word_count or 0) >= 350 and has_real_img


def build_robots_meta_and_ai_crawler_policy(sitemap_urls):
    """20. Menghasilkan konten robots.txt optimal untuk Googlebot, Googlebot-News, Bingbot, dan daftar sitemap lengkap."""
    lines = [
        "User-agent: Googlebot",
        "Allow: /",
        "",
        "User-agent: Googlebot-News",
        "Allow: /",
        "",
        "User-agent: Bingbot",
        "Allow: /",
        "",
        "User-agent: *",
        "Allow: /",
        "Disallow: /api/*.tmp",
        "",
    ]
    for sm_url in deduplicate_urls_preserve_order(sitemap_urls):
        lines.append(f"Sitemap: {sm_url}")
    return "\n".join(lines) + "\n"


# --- 100 FUNGSI TAMBAHAN: ULTRA GOOGLE INDEXING, E-E-A-T, CWV, A11Y, URL HYGIENE & DIAGNOSTICS ---

# [Group A: Technical SEO & Meta Hygiene (1-10)]

def inject_viewport_and_charset_guard(html_content):
    """1. Memastikan meta charset UTF-8 dan viewport responsif selalu terpasang di awal <head>."""
    if not html_content or "<head>" not in html_content:
        return html_content
    additions = []
    if 'charset=' not in html_content.lower():
        additions.append('    <meta charset="UTF-8">')
    if 'name="viewport"' not in html_content.lower():
        additions.append('    <meta name="viewport" content="width=device-width, initial-scale=1.0">')
    if not additions:
        return html_content
    return html_content.replace("<head>", "<head>\n" + "\n".join(additions), 1)


def inject_theme_color_meta(html_content, color="#2563eb"):
    """2. Menambahkan meta theme-color untuk tampilan browser mobile & sinyal PWA."""
    if not html_content or 'name="theme-color"' in html_content or "</head>" not in html_content:
        return html_content
    return html_content.replace("</head>", f'    <meta name="theme-color" content="{escape_html_text(color)}">\n</head>', 1)


def inject_apple_mobile_web_app_meta(html_content, app_title="Global News Desk"):
    """3. Menambahkan meta mobile-web-app-capable & title untuk pengalaman iOS/Android web app."""
    if not html_content or 'apple-mobile-web-app-title' in html_content or "</head>" not in html_content:
        return html_content
    tags = (
        '    <meta name="apple-mobile-web-app-capable" content="yes">\n'
        f'    <meta name="apple-mobile-web-app-title" content="{escape_html_text(app_title)}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_format_detection_meta(html_content):
    """4. Mencegah browser mobile mengubah angka ID/tahun artikel menjadi tautan telepon otomatis."""
    if not html_content or 'name="format-detection"' in html_content or "</head>" not in html_content:
        return html_content
    return html_content.replace("</head>", '    <meta name="format-detection" content="telephone=no">\n</head>', 1)


def inject_googlebot_news_meta(html_content, keywords_str=""):
    """5. Menambahkan meta news_keywords & Googlebot directive khusus artikel berita terbaru."""
    if not html_content or "</head>" not in html_content:
        return html_content
    tags = []
    if keywords_str and 'name="news_keywords"' not in html_content:
        tags.append(f'    <meta name="news_keywords" content="{escape_html_text(keywords_str)}">')
    if 'name="googlebot-news"' not in html_content:
        tags.append('    <meta name="googlebot-news" content="index, follow">')
    if not tags:
        return html_content
    return html_content.replace("</head>", "\n".join(tags) + "\n</head>", 1)


def inject_rating_and_distribution_meta(html_content):
    """6. Menambahkan meta rating=general & distribution=global untuk klasifikasi crawler standar."""
    if not html_content or 'name="rating"' in html_content or "</head>" not in html_content:
        return html_content
    tags = (
        '    <meta name="rating" content="general">\n'
        '    <meta name="distribution" content="global">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_revisit_after_meta(html_content, interval="1 hour"):
    """7. Menambahkan meta revisit-after sebagai petunjuk frekuensi pembaruan halaman ke crawler."""
    if not html_content or 'name="revisit-after"' in html_content or "</head>" not in html_content:
        return html_content
    return html_content.replace("</head>", f'    <meta name="revisit-after" content="{escape_html_text(interval)}">\n</head>', 1)


def normalize_meta_description_length(desc, min_len=70, max_len=155):
    """8. Menormalkan panjang meta description agar ideal di Google SERP (70-155 karakter, tanpa terpotong di tengah kata)."""
    clean = re.sub(r"\s+", " ", str(desc or "")).strip()
    if len(clean) > max_len:
        cut = clean[:max_len].rsplit(" ", 1)[0].strip()
        clean = (cut or clean[:max_len - 3]).rstrip(".,;:") + "..."
    if len(clean) < min_len and clean:
        clean = f"{clean} Read full hourly English coverage on Global News Desk."[:max_len]
    return clean


def ensure_single_title_tag(html_content):
    """9. Memastikan hanya ada satu tag <title> di <head> agar tidak membingungkan parser mesin pencari."""
    if not html_content:
        return html_content
    matches = list(re.finditer(r"<title>.*?</title>", html_content, flags=re.IGNORECASE | re.DOTALL))
    if len(matches) <= 1:
        return html_content
    kept = matches[0].group(0)
    cleaned = re.sub(r"<title>.*?</title>", "", html_content, flags=re.IGNORECASE | re.DOTALL)
    return cleaned.replace("<head>", f"<head>\n    {kept}", 1)


def strip_html_comments_for_minification(html_content):
    """10. Menghapus komentar HTML berlebih di luar conditional IE agar payload HTML lebih ringan."""
    if not html_content:
        return html_content
    return re.sub(r"<!--(?!\[if).*?-->", "", html_content, flags=re.DOTALL)


# [Group B: Structured Data & Rich Snippets JSON-LD (11-20)]

def generate_dataset_or_report_meta_jsonld(total_articles, last_build_iso):
    """11. Menghasilkan JSON-LD DataCatalog untuk endpoint /api/articles.json agar terbaca sebagai katalog berita terstruktur."""
    schema = {
        "@context": "https://schema.org",
        "@type": "DataCatalog",
        "name": "Global News Desk Article Catalog",
        "url": f"{BASE_URL}/api/articles.json",
        "dateModified": last_build_iso,
        "inLanguage": "en",
        "description": f"Structured English news archive containing {int(total_articles)} curated articles.",
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_news_media_item_list_jsonld(rows, list_name, page_url):
    """12. Membuat JSON-LD ItemList ringkas berisi judul & URL untuk halaman hub/digest."""
    elements = [
        {"@type": "ListItem", "position": idx, "name": str(r[1])[:110], "url": get_article_abs_url(r[1], r[0])}
        for idx, r in enumerate(list(rows)[:25], 1)
    ]
    schema = {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "name": list_name,
        "url": page_url,
        "numberOfItems": len(elements),
        "itemListElement": elements,
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_author_person_jsonld(author_name="Global News Desk Editor"):
    """13. Menambahkan JSON-LD Person / Author terstruktur di artikel untuk memperkuat sinyal E-E-A-T."""
    schema = {
        "@context": "https://schema.org",
        "@type": "Person",
        "name": author_name,
        "url": f"{BASE_URL}/about.html",
        "worksFor": {"@type": "NewsMediaOrganization", "name": "Global News Desk"},
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_publisher_contact_point_jsonld():
    """14. Membuat JSON-LD ContactPoint penerbit berita untuk halaman About/Contact."""
    schema = {
        "@context": "https://schema.org",
        "@type": "NewsMediaOrganization",
        "name": "Global News Desk",
        "url": f"{BASE_URL}/",
        "contactPoint": {
            "@type": "ContactPoint",
            "contactType": "editorial support",
            "url": f"{BASE_URL}/contact.html",
            "availableLanguage": ["English"],
        },
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_howto_summary_jsonld(title, html_content):
    """15. Membuat JSON-LD HowTo otomatis jika judul artikel bertipe panduan ('How to ...') dengan langkah terstruktur."""
    if not str(title or "").lower().startswith("how to"):
        return ""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    paras = [p.get_text(" ", strip=True) for p in soup.find_all("p") if len(p.get_text(strip=True)) > 40][:4]
    if len(paras) < 2:
        return ""
    steps = [{"@type": "HowToStep", "position": i, "text": p[:220]} for i, p in enumerate(paras, 1)]
    schema = {"@context": "https://schema.org", "@type": "HowTo", "name": str(title)[:110], "step": steps}
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_video_or_media_placeholder_schema(img_url, title, pub_iso):
    """16. Menghasilkan JSON-LD ImageObject eksplisit untuk gambar utama artikel agar cepat terindeks di Google Images."""
    if not img_url or img_url == DEFAULT_PLACEHOLDER_IMG:
        return ""
    schema = {
        "@context": "https://schema.org",
        "@type": "ImageObject",
        "contentUrl": img_url,
        "url": img_url,
        "name": str(title)[:110],
        "uploadDate": pub_iso,
        "representativeOfPage": True,
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def validate_jsonld_blocks_in_html(html_content):
    """17. Memvalidasi seluruh blok JSON-LD dalam HTML dan menghapus blok rusak agar Rich Results Test bersih."""
    if not html_content or "application/ld+json" not in html_content:
        return html_content

    def _check_block(match):
        raw_body = match.group(1).strip()
        try:
            json.loads(raw_body)
            return match.group(0)
        except Exception:
            return ""

    return re.sub(
        r'<script\s+type=["\']application/ld\+json["\']\s*>(.*?)</script>',
        _check_block,
        html_content,
        flags=re.IGNORECASE | re.DOTALL,
    )


def deduplicate_jsonld_scripts(html_content):
    """18. Menghapus skrip JSON-LD yang identik/duplikat di dalam satu halaman HTML."""
    if not html_content or "application/ld+json" not in html_content:
        return html_content
    seen = set()

    def _dedupe(match):
        body = match.group(1).strip()
        if body in seen:
            return ""
        seen.add(body)
        return match.group(0)

    return re.sub(
        r'<script\s+type=["\']application/ld\+json["\']\s*>(.*?)</script>',
        _dedupe,
        html_content,
        flags=re.IGNORECASE | re.DOTALL,
    )


def inject_schema_dateline_and_wordcount(article_schema, word_count, section):
    """19. Memperkaya objek NewsArticle JSON-LD dengan wordCount, articleSection, dan isAccessibleForFree."""
    if not isinstance(article_schema, dict):
        return article_schema
    article_schema["wordCount"] = max(1, int(word_count or 1))
    article_schema["articleSection"] = str(section or "General")
    article_schema["isAccessibleForFree"] = True
    return article_schema


def generate_category_collection_jsonld(category_name, cat_url, count):
    """20. Menghasilkan JSON-LD CollectionPage untuk halaman arsip per kategori (/category-*.html)."""
    schema = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": f"{category_name} News",
        "url": cat_url,
        "inLanguage": "en",
        "numberOfItems": int(count or 0),
        "dateModified": format_iso_local(now_local()),
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


# [Group C: Google Discover, E-E-A-T & Trust Signals (21-30)]

def generate_editorial_attribution_box(source_name, source_url, pub_iso):
    """21. Membuat kotak atribusi sumber & waktu terbit resmi sebagai sinyal transparansi E-E-A-T."""
    safe_src = escape_html_text(source_name or "Original Publisher")
    safe_url = escape_html_text(source_url or BASE_URL)
    date_lbl, rel_age, dt_attr = format_relative_age(pub_iso)
    rel_part = f" ({rel_age})" if rel_age else ""
    return (
        '<div class="eeat-attribution" style="margin:18px 0;padding:12px 16px;background:var(--bg-color,#f8fafc);'
        'border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;color:var(--text-muted,#64748b);">'
        f'<strong>📰 Editorial Attribution:</strong> Curated from <strong>{safe_src}</strong> '
        f'on <time datetime="{dt_attr or pub_iso}">{escape_html_text(date_lbl + rel_part)}</time>. '
        f'<a href="{safe_url}" target="_blank" rel="nofollow noopener noreferrer" style="color:var(--primary,#2563eb);font-weight:600;">Verify original report &rarr;</a>'
        '</div>'
    )


def generate_corrections_policy_footer_badge():
    """22. Menghasilkan badge HTML tautan cepat ke Editorial & Corrections Policy."""
    return '<a href="editorial-policy.html" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">Corrections Policy</a>'


def generate_live_update_freshness_badge(pub_iso):
    """23. Menampilkan badge 'FRESH <1H' atau 'TODAY' untuk artikel baru terbit agar pengguna & bot langsung mengenali kesegaran."""
    dt = parse_to_utc(pub_iso)
    if dt is None:
        return ""
    age_hours = (now_utc() - dt).total_seconds() / 3600.0
    if age_hours <= 1.0:
        return '<span style="background:#dcfce7;color:#166534;padding:2px 7px;border-radius:6px;font-size:11px;font-weight:800;margin-left:6px;">⚡ NEW &lt;1H</span>'
    if dt.astimezone(LOCAL_TZ).date() == now_local().date():
        return '<span style="background:#dbeafe;color:#1e40af;padding:2px 7px;border-radius:6px;font-size:11px;font-weight:700;margin-left:6px;">🕒 TODAY</span>'
    return ""


def detect_clickbait_or_allcaps_title(title):
    """24. Mendeteksi judul ALL-CAPS atau tanda seru berlebih yang menurunkan peluang lolos Google Discover."""
    t = str(title or "").strip()
    if not t:
        return True
    alpha = [c for c in t if c.isalpha()]
    upper_ratio = (sum(1 for c in alpha if c.isupper()) / len(alpha)) if alpha else 0
    return upper_ratio > 0.65 or "!!!" in t or "???" in t


def sanitize_title_for_discover(title):
    """25. Menormalkan judul ALL-CAPS atau tanda baca berlebih agar sesuai pedoman editorial Google Discover."""
    t = normalize_article_title(title)
    if detect_clickbait_or_allcaps_title(t):
        t = re.sub(r"[!?]{2,}", ".", t)
        if t.isupper():
            t = t.title()
    return t


def calculate_eeat_completeness_score(has_source, has_date, has_author, word_count, has_image):
    """26. Menghitung skor kelengkapan E-E-A-T (0-100) untuk audit kualitas tiap halaman artikel."""
    score = 0
    if has_source:
        score += 25
    if has_date:
        score += 20
    if has_author:
        score += 15
    if int(word_count or 0) >= 350:
        score += 25
    if has_image:
        score += 15
    return score


def generate_privacy_and_terms_pages():
    """27. Membuat privacy-policy.html dan terms.html standar untuk kepatuhan AdSense, Trust & E-E-A-T."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    docs = {
        "privacy-policy.html": (
            "Privacy Policy",
            "Global News Desk uses local browser storage solely for reading preferences (theme, bookmarks, reading streak). We do not sell personal user data."
        ),
        "terms.html": (
            "Terms of Service",
            "All news summaries link directly to their respective original publishers. Content is provided for informational purposes only."
        ),
    }
    urls = []
    for fname, (heading, text) in docs.items():
        u = f"{BASE_URL}/{fname}"
        urls.append(u)
        html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{heading} | Global News Desk</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{u}">
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>{heading}</h1>
    <p>{text}</p>
</body>
</html>"""
        html_doc = apply_shared_page_theme_and_footer(html_doc)
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(html_doc)
    return urls


def generate_contact_page():
    """28. Membuat halaman contact.html dengan ContactPoint JSON-LD untuk kredibilitas penerbit berita."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    u = f"{BASE_URL}/contact.html"
    schema = generate_publisher_contact_point_jsonld()
    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Contact Editorial Team | Global News Desk</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{u}">
    {schema}
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>Contact Global News Desk</h1>
    <p>For source attribution updates, corrections, or syndication inquiries, please contact our editorial desk via the repository issue tracker or site administrator email.</p>
</body>
</html>"""
    doc = apply_shared_page_theme_and_footer(doc)
    with open(os.path.join(OUTPUT_DIR, "contact.html"), "w", encoding="utf-8") as f:
        f.write(doc)
    return u


def generate_editorial_team_page():
    """29. Membuat halaman authors.html (profil tim redaksi) untuk memperkuat otoritas berita di Google."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    u = f"{BASE_URL}/authors.html"
    schema = generate_author_person_jsonld("Global News Desk Editor")
    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Editorial Team | Global News Desk</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{u}">
    {schema}
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>Editorial Team</h1>
    <p><strong>Global News Desk Editor</strong> oversees hourly English news curation, source verification, and structured metadata compliance across AI, hardware, EV, gadgets, and business coverage.</p>
</body>
</html>"""
    doc = apply_shared_page_theme_and_footer(doc)
    with open(os.path.join(OUTPUT_DIR, "authors.html"), "w", encoding="utf-8") as f:
        f.write(doc)
    return u


def inject_trust_links_into_html_head(html_content, is_inside_subdir=False):
    """30. Menambahkan link rel='author' dan rel='privacy-policy' di <head> untuk sinyal kepercayaan otomatis."""
    if not html_content or 'rel="author"' in html_content or "</head>" not in html_content:
        return html_content
    prefix = "../" if is_inside_subdir else ""
    tags = (
        f'    <link rel="author" href="{prefix}authors.html">\n'
        f'    <link rel="privacy-policy" href="{prefix}privacy-policy.html">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


# [Group D: Core Web Vitals & Performance Optimization (31-40)]

def inject_critical_css_hints(html_content):
    """31. Menambahkan aturan CSS content-visibility:auto untuk mempercepat rendering daftar kartu panjang (LCP/INP)."""
    if not html_content or "content-visibility" in html_content or "</style>" not in html_content:
        return html_content
    rule = "\n        .article-card { content-visibility: auto; contain-intrinsic-size: 380px; }\n"
    return html_content.replace("</style>", rule + "    </style>", 1)


def add_fetchpriority_high_to_hero_image(html_content):
    """32. Menambahkan fetchpriority='high' pada gambar pertama halaman agar skor Largest Contentful Paint (LCP) lebih cepat."""
    if not html_content or 'fetchpriority=' in html_content:
        return html_content
    return re.sub(r"<img\b", '<img fetchpriority="high"', html_content, count=1, flags=re.IGNORECASE)


def ensure_img_explicit_aspect_ratio_style(html_content):
    """33. Menambahkan style aspect-ratio fallback pada gambar konten untuk mencegah pergeseran tata letak (CLS = 0)."""
    if not html_content:
        return html_content
    return re.sub(
        r'<img(?![^>]*aspect-ratio)([^>]*?)style="([^"]*)"',
        r'<img\1style="\2; aspect-ratio:16/9; object-fit:cover;"',
        html_content,
        flags=re.IGNORECASE,
    )


def optimize_inline_css_whitespace(html_content):
    """34. Memadatkan spasi berlebih pada blok <style> agar ukuran HTML lebih ramping tanpa merusak CSS."""
    if not html_content:
        return html_content

    def _minify_css(match):
        css = re.sub(r"\s+", " ", match.group(1)).strip()
        return f"<style>{css}</style>"

    return re.sub(r"<style>(.*?)</style>", _minify_css, html_content, flags=re.DOTALL | re.IGNORECASE)


def inject_dns_prefetch_for_cdns(html_content, domains=None):
    """35. Menambahkan dns-prefetch untuk domain CDN dan pihak ketiga yang umum dipakai halaman."""
    if not html_content or "</head>" not in html_content:
        return html_content
    targets = domains or ["https://via.placeholder.com", "https://api.whatsapp.com"]
    hints = []
    for d in targets:
        if d not in html_content:
            hints.append(f'    <link rel="dns-prefetch" href="{escape_html_text(d)}">')
    if not hints:
        return html_content
    return html_content.replace("</head>", "\n".join(hints) + "\n</head>", 1)


def remove_empty_html_tags(html_content):
    """36. Membersihkan paragraf atau span kosong sisa pembersihan HTML agar DOM tetap bersih."""
    if not html_content:
        return html_content
    return re.sub(r"<(p|div|span)>\s*</\1>", "", html_content, flags=re.IGNORECASE)


def limit_dom_node_depth_warning(html_content, max_nodes=2500):
    """37. Menghitung jumlah tag HTML halaman untuk memastikan ukuran DOM tetap ramah Core Web Vitals (< 2500 node)."""
    if not html_content:
        return 0
    return len(re.findall(r"<[a-zA-Z][^>]*>", html_content))


def inject_prefers_color_scheme_meta(html_content):
    """38. Menambahkan meta color-scheme light dark agar browser tidak mengalami flash putih saat dark mode."""
    if not html_content or 'name="color-scheme"' in html_content or "</head>" not in html_content:
        return html_content
    return html_content.replace("</head>", '    <meta name="color-scheme" content="light dark">\n</head>', 1)


def generate_service_worker_cache_stub():
    """39. Membuat sw.js ringan (network-first untuk HTML/feed, cache fallback offline) untuk PWA & kecepatan navigasi."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    sw_code = """const CACHE_NAME = 'gnd-portal-v1';
self.addEventListener('install', (e) => { self.skipWaiting(); });
self.addEventListener('activate', (e) => { e.waitUntil(self.clients.claim()); });
self.addEventListener('fetch', (e) => {
  if (e.request.method !== 'GET') return;
  e.respondWith(
    fetch(e.request).then((resp) => {
      if (resp && resp.status === 200 && resp.type === 'basic') {
        const clone = resp.clone();
        caches.open(CACHE_NAME).then((cache) => cache.put(e.request, clone));
      }
      return resp;
    }).catch(() => caches.match(e.request))
  );
});
"""
    out_path = os.path.join(OUTPUT_DIR, "sw.js")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(sw_code)
    return out_path


def register_service_worker_snippet(html_content):
    """40. Mendaftarkan sw.js secara aman di halaman utama sebelum </body>."""
    if not html_content or "serviceWorker.register" in html_content or "</body>" not in html_content:
        return html_content
    snippet = "<script>if('serviceWorker' in navigator){navigator.serviceWorker.register('sw.js').catch(()=>{});}</script>\n</body>"
    return snippet.join(html_content.rsplit("</body>", 1))


# [Group E: Content Quality, Readability & English Validation (41-50)]

def compute_flesch_reading_ease(text):
    """41. Menghitung skor Flesch Reading Ease bahasa Inggris (0-100) untuk mengukur keterbacaan artikel."""
    plain = re.sub(r"\s+", " ", str(text or "")).strip()
    words = re.findall(r"\b[a-zA-Z]+\b", plain)
    if len(words) < 10:
        return 60.0
    sentences = max(1, len(re.findall(r"[.!?]+", plain)))
    syllables = sum(max(1, len(re.findall(r"[aeiouyAEIOUY]+", w))) for w in words)
    score = 206.835 - 1.015 * (len(words) / sentences) - 84.6 * (syllables / len(words))
    return round(max(0.0, min(100.0, score)), 2)


def detect_sentence_repetition_ratio(html_content):
    """42. Mengukur rasio kalimat duplikat (0.0-1.0) untuk mendeteksi teks scraping berulang."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    sents = [s.strip().lower() for s in re.split(r"[.!?]+", plain) if len(s.strip()) > 25]
    if not sents:
        return 0.0
    unique_sents = set(sents)
    return round(1.0 - (len(unique_sents) / len(sents)), 3)


def strip_boilerplate_social_prompts(html_content):
    """43. Menghapus kalimat ajakan follow/share/comment boilerplate hasil scraping dari isi artikel."""
    if not html_content:
        return html_content
    boilerplate = (
        "follow us on twitter", "follow us on x", "like us on facebook",
        "join our telegram", "leave a comment", "share this article",
        "click here to subscribe", "download our app"
    )
    try:
        soup = BeautifulSoup(str(html_content), "html.parser")
        for p in soup.find_all(["p", "li"]):
            txt = p.get_text(" ", strip=True).lower()
            if any(bp in txt for bp in boilerplate) and len(txt) < 180:
                p.decompose()
        return str(soup)
    except Exception:
        return html_content


def ensure_balanced_paragraph_lengths(html_content, max_chars=900):
    """44. Memecah paragraf super panjang (> 900 karakter) menjadi 2 paragraf agar nyaman dibaca di mobile."""
    if not html_content:
        return html_content
    try:
        soup = BeautifulSoup(str(html_content), "html.parser")
        changed = False
        for p in list(soup.find_all("p")):
            txt = p.get_text(" ", strip=True)
            if len(txt) > max_chars and not p.find("a"):
                sents = [s.strip() for s in re.split(r"(?<=[.!?])\s+", txt) if s.strip()]
                if len(sents) >= 3:
                    mid = len(sents) // 2
                    p1 = soup.new_tag("p")
                    p1.string = " ".join(sents[:mid])
                    p2 = soup.new_tag("p")
                    p2.string = " ".join(sents[mid:])
                    p.replace_with(p1)
                    p1.insert_after(p2)
                    changed = True
        return str(soup) if changed else html_content
    except Exception:
        return html_content


def count_unique_lexical_words(text):
    """45. Menghitung jumlah kata unik bermakna (>= 3 huruf) di luar stop-word."""
    words = re.findall(r"\b[a-zA-Z]{3,}\b", str(text or "").lower())
    return len({w for w in words if w not in STOP_WORDS})


def calculate_lexical_diversity_ratio(text):
    """46. Menghitung rasio keragaman kosakata (type-token ratio) untuk mendeteksi konten berkualitas rendah."""
    words = re.findall(r"\b[a-zA-Z]{3,}\b", str(text or "").lower())
    if not words:
        return 0.0
    return round(len(set(words)) / len(words), 3)


def detect_spam_or_promo_phrases(text):
    """47. Mendeteksi indikasi kalimat promosi/spam umum pada teks scraping."""
    low = str(text or "").lower()
    spam_terms = ("buy now", "limited time offer", "sponsored post", "casino", "promo code", "discount code")
    return any(term in low for term in spam_terms)


def extract_named_entities_heuristic(text, limit=10):
    """48. Mengekstrak entitas nama/brand (kata berhuruf kapital) teratas dari artikel sebagai topik SEO."""
    candidates = re.findall(r"\b[A-Z][a-zA-Z0-9]{2,}\b", str(text or ""))
    filtered = [c for c in candidates if c.lower() not in STOP_WORDS]
    return [name for name, _ in Counter(filtered).most_common(limit)]


def generate_auto_summary_excerpt(html_content, max_chars=240):
    """49. Membuat ringkasan teks bersih tanpa HTML untuk snippet meta, JSON API, dan kartu berita."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    plain = re.sub(r"\s+", " ", plain).strip()
    if len(plain) <= max_chars:
        return plain
    return plain[:max_chars].rsplit(" ", 1)[0].rstrip(".,;:") + "..."


def verify_strict_english_headline(title):
    """50. Memvalidasi bahwa judul berita mayoritas ASCII & tidak mengandung kata non-Inggris umum."""
    t = str(title or "").strip()
    if len(t) < 8:
        return False
    ascii_ratio = sum(1 for c in t if 32 <= ord(c) <= 126) / len(t)
    if ascii_ratio < 0.85:
        return False
    non_en = {"yang", "dengan", "untuk", "adalah", "dalam", "dari", "ini", "itu", "pada", "akan", "tidak"}
    tokens = set(re.findall(r"\b[a-z]+\b", t.lower()))
    return len(tokens & non_en) == 0


# [Group F: Internal Linking, Hubs & Crawl Depth Optimization (51-60)]

def build_source_archive_pages(rows, min_articles=3, max_sources=20):
    """51. Membuat halaman arsip per sumber penerbit (/source-<slug>.html) untuk memperkaya struktur internal link."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    by_src = defaultdict(list)
    for row in rows:
        src = extract_source_domain(row[6])
        by_src[src].append(row)

    eligible = sorted(
        [(s, items) for s, items in by_src.items() if len(items) >= min_articles],
        key=lambda x: len(x[1]),
        reverse=True,
    )[:max_sources]

    urls = []
    for src, items in eligible:
        slug = re.sub(r"[^a-z0-9]+", "-", src.lower()).strip("-") or "source"
        fname = f"source-{slug}.html"
        full_u = f"{BASE_URL}/{fname}"
        urls.append(full_u)
        lis = []
        for r in items[:100]:
            aid, judul, _, _, tgl, _, _ = r
            rel_u = get_article_rel_url(judul, aid)
            lbl, rel_age, _ = format_relative_age(tgl)
            lis.append(f'<li style="margin-bottom:8px;"><a href="{rel_u}" style="color:#2563eb;text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a> <span style="color:#64748b;font-size:12px;">({escape_html_text(lbl)} {escape_html_text(rel_age)})</span></li>')
        doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{escape_html_text(src)} News Archive ({len(items)} Articles) | Global News Desk</title>
    <meta name="robots" content="index, follow, max-image-preview:large">
    <link rel="canonical" href="{full_u}">
    <style>body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}</style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="today.html" style="color:#2563eb;text-decoration:none;">Today's News</a></p>
    <h1>🌐 Source Archive: {escape_html_text(src)}</h1>
    <p style="color:#64748b;">Showing {len(lis)} curated English articles originally reported by {escape_html_text(src)}.</p>
    <ul style="padding-left:20px;">{''.join(lis)}</ul>
</body>
</html>"""
        doc = apply_shared_page_theme_and_footer(doc)
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(doc)
    return urls


def build_hourly_timeline_index_page(rows):
    """52. Membuat halaman timeline.html yang mengelompokkan artikel per jam (YYYY-MM-DD HH:00) untuk sinyal berita live."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for r in list(rows)[:200]:
        dt = parse_to_utc(r[4])
        hour_key = dt.astimezone(LOCAL_TZ).strftime("%Y-%m-%d %H:00") if dt else "Recent"
        grouped[hour_key].append(r)

    sections = []
    for hk in sorted(grouped.keys(), reverse=True):
        lis = "".join(
            f'<li style="margin-bottom:6px;"><a href="{get_article_rel_url(r[1], r[0])}" style="color:#2563eb;text-decoration:none;">#{r[0]}. {escape_html_text(r[1])}</a></li>'
            for r in grouped[hk]
        )
        sections.append(f'<section style="margin-bottom:20px;"><h2>🕒 {escape_html_text(hk)} ({len(grouped[hk])})</h2><ul style="padding-left:20px;">{lis}</ul></section>')

    u = f"{BASE_URL}/timeline.html"
    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta http-equiv="content-language" content="en">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Hourly News Timeline | Global News Desk</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{u}">
    <style>body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}</style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="today.html" style="color:#2563eb;text-decoration:none;">Today's Digest</a></p>
    <h1>⏱️ Hourly English News Timeline</h1>
    {''.join(sections)}
</body>
</html>"""
    doc = apply_shared_page_theme_and_footer(doc)
    with open(os.path.join(OUTPUT_DIR, "timeline.html"), "w", encoding="utf-8") as f:
        f.write(doc)
    return u


def build_top_entities_cloud_widget(rows, limit=18):
    """53. Membuat blok link HTML ke halaman /tag-*.html terpopuler untuk meningkatkan crawl depth ke hub tag."""
    counts = Counter()
    for r in rows:
        for tok in set(re.findall(r"\b[A-Z][a-zA-Z0-9]{2,}\b", str(r[1]))):
            tl = tok.lower()
            if tl not in STOP_WORDS:
                counts[tl] += 1
    top = [t for t, c in counts.most_common(limit) if c >= 3]
    if not top:
        return ""
    links = " ".join(
        f'<a href="tag-{re.sub(r"[^a-z0-9]+", "-", t).strip("-")}.html" style="display:inline-block;margin:3px;padding:4px 10px;border:1px solid var(--border,#e2e8f0);border-radius:14px;font-size:12px;color:var(--primary,#2563eb);text-decoration:none;">#{escape_html_text(t.title())}</a>'
        for t in top
    )
    return f'<div style="margin:14px 0;text-align:center;">{links}</div>'


def generate_breadcrumb_html_bar(category, title, is_inside_subdir=True):
    """54. Membuat breadcrumb navigasi HTML visual di bawah judul artikel yang selaras dengan BreadcrumbList JSON-LD."""
    prefix = "../" if is_inside_subdir else ""
    cat_href = f"{prefix}{get_category_filename(category)}"
    return (
        '<nav aria-label="Breadcrumb" style="font-size:12px;color:var(--text-muted,#64748b);margin-bottom:10px;">'
        f'<a href="{prefix}index.html" style="color:var(--primary,#2563eb);text-decoration:none;">Home</a> &rsaquo; '
        f'<a href="{cat_href}" style="color:var(--primary,#2563eb);text-decoration:none;">{escape_html_text(category)}</a> &rsaquo; '
        f'<span>{escape_html_text(str(title)[:60])}</span>'
        '</nav>'
    )


def inject_related_category_pills(category, all_categories, is_inside_subdir=True):
    """55. Membuat bar tautan cepat antar-kategori di bagian bawah artikel agar crawler mudah berpindah klaster topik."""
    prefix = "../" if is_inside_subdir else ""
    pills = []
    for cat in all_categories:
        if cat == "All" or cat == category:
            continue
        pills.append(
            f'<a href="{prefix}{get_category_filename(cat)}" style="display:inline-block;padding:4px 10px;border-radius:14px;'
            f'border:1px solid var(--border,#e2e8f0);font-size:12px;color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">{escape_html_text(cat)}</a>'
        )
    if not pills:
        return ""
    return f'<div style="margin-top:16px;display:flex;flex-wrap:wrap;gap:6px;align-items:center;"><strong style="font-size:12px;color:var(--text-muted,#64748b);">Explore Sections:</strong> {" ".join(pills)}</div>'


def find_orphan_candidates_in_rows(rows, linked_ids):
    """56. Mengidentifikasi ID artikel yang belum masuk daftar tautan unggulan agar bisa diprioritaskan."""
    linked_set = set(linked_ids or [])
    return [r for r in rows if r[0] not in linked_set]


def build_orphan_rescue_links_block(rows, linked_ids, limit=10):
    """57. Membuat blok tautan penyelamat bagi artikel lama agar tidak menjadi halaman yatim (orphan page)."""
    orphans = find_orphan_candidates_in_rows(rows, linked_ids)[:limit]
    if not orphans:
        return ""
    lis = "".join(
        f'<li><a href="{get_article_rel_url(r[1], r[0])}" style="color:var(--primary,#2563eb);text-decoration:none;">#{r[0]}. {escape_html_text(r[1])}</a></li>'
        for r in orphans
    )
    return f'<div style="margin-top:18px;font-size:13px;"><strong>📚 More from the Archive:</strong><ul>{lis}</ul></div>'


def generate_cross_category_links_footer(all_categories, is_inside_subdir=True):
    """58. Membuat daftar tautan teks ke seluruh halaman kategori untuk footer navigasi HTML."""
    prefix = "../" if is_inside_subdir else ""
    return " | ".join(
        f'<a href="{prefix}{get_category_filename(c)}" style="color:var(--primary,#2563eb);text-decoration:none;">{escape_html_text(c)}</a>'
        for c in all_categories if c != "All"
    )


def compute_internal_link_density(html_content):
    """59. Menghitung jumlah tautan internal per halaman artikel untuk memastikan rasio navigasi sehat."""
    if not html_content:
        return 0
    soup = BeautifulSoup(str(html_content), "html.parser")
    return sum(1 for a in soup.find_all("a", href=True) if not a["href"].startswith(("http://", "https://")))


def ensure_clean_anchor_texts(html_content):
    """60. Mengganti teks tautan generik ('click here') menjadi teks lebih deskriptif untuk aksesibilitas & SEO."""
    if not html_content:
        return html_content
    return re.sub(r">(\s*)click here(\s*)<", r">\1Read full source details\2<", html_content, flags=re.IGNORECASE)


# [Group G: Sitemaps, Feeds, Indexing APIs & Ping Protocols (61-70)]

def generate_category_sitemaps(rows):
    """61. Membuat file sitemap-categories.xml terpisah khusus URL halaman kategori, hub, tag, dan timeline."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_iso = format_iso_local(now_local())
    urls = [f"{BASE_URL}/today.html", f"{BASE_URL}/timeline.html", f"{BASE_URL}/archive.html"]
    cats = sorted({detect_category(r[1]) for r in rows})
    for c in cats:
        urls.append(f"{BASE_URL}/{get_category_filename(c)}")
    entries = "\n".join(
        f'  <url><loc>{xml_escape(u)}</loc><lastmod>{now_iso}</lastmod><changefreq>hourly</changefreq><priority>0.8</priority></url>'
        for u in urls
    )
    xml_doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{entries}\n</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "sitemap-categories.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_doc)
    return "sitemap-categories.xml"


def generate_video_or_rich_media_sitemap_stub():
    """62. Menyiapkan sitemap-discovery.xml ringkas untuk halaman statis kepercayaan & hub utama."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_iso = format_iso_local(now_local())
    pages = ["about.html", "editorial-policy.html", "authors.html", "contact.html", "privacy-policy.html", "terms.html"]
    entries = "\n".join(
        f'  <url><loc>{xml_escape(BASE_URL + "/" + p)}</loc><lastmod>{now_iso}</lastmod><changefreq>monthly</changefreq><priority>0.5</priority></url>'
        for p in pages
    )
    xml_doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{entries}\n</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "sitemap-trust.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_doc)
    return "sitemap-trust.xml"


def validate_xml_well_formedness(xml_path):
    """63. Memvalidasi bahwa file XML sitemap/feed bebas syntax error menggunakan ElementTree."""
    import xml.etree.ElementTree as ET
    if not xml_path or not os.path.exists(xml_path):
        return False
    try:
        ET.parse(xml_path)
        return True
    except Exception:
        return False


def compress_sitemap_gzip(xml_path):
    """64. Membuat versi terkompresi .xml.gz untuk mempercepat unduhan sitemap oleh Googlebot."""
    if not xml_path or not os.path.exists(xml_path):
        return None
    gz_path = f"{xml_path}.gz"
    try:
        with open(xml_path, "rb") as src, gzip.open(gz_path, "wb") as dst:
            shutil.copyfileobj(src, dst)
        return gz_path
    except Exception:
        return None


def ping_bing_sitemap_legacy_safe(sitemap_url=None):
    """65. Mengirim notifikasi pembaruan sitemap secara aman (timeout pendek, non-blocking error)."""
    target = sitemap_url or f"{BASE_URL}/sitemapindex.xml"
    try:
        resp = requests.get(f"https://www.google.com/ping?sitemap={target}", timeout=6)
        return resp.status_code in (200, 202, 404, 410)
    except Exception:
        return False


def generate_rss_category_index_opml(categories):
    """66. Membuat category_feeds.opml berisi seluruh feed RSS per kategori untuk agregator berita."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    outlines = []
    for cat in categories:
        if cat == "All":
            continue
        cat_file = f"feed-{cat.lower().replace(' & ', '-').replace(' ', '-')}.xml"
        if os.path.exists(os.path.join(OUTPUT_DIR, cat_file)):
            outlines.append(
                f'    <outline type="rss" text="{xml_escape(cat)}" title="{xml_escape(cat)}" xmlUrl="{xml_escape(BASE_URL + "/" + cat_file)}"/>'
            )
    doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n<opml version="2.0">\n'
        '  <head><title>Global News Desk Category Feeds</title></head>\n  <body>\n'
        + "\n".join(outlines)
        + ("\n" if outlines else "")
        + "  </body>\n</opml>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "category_feeds.opml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(doc)
    return out_path


def build_rss_discovery_json_manifest(categories):
    """67. Membuat api/feeds.json berisi daftar lengkap feed RSS, Atom, dan JSON Feed situs."""
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    payload = {
        "updated_at": format_iso_local(now_local()),
        "main_rss": f"{BASE_URL}/feed.xml",
        "atom": f"{BASE_URL}/atom.xml",
        "json_feed": f"{BASE_URL}/feed.json",
        "category_feeds": {
            c: f"{BASE_URL}/feed-{c.lower().replace(' & ', '-').replace(' ', '-')}.xml"
            for c in categories if c != "All"
        },
    }
    out_path = os.path.join(api_dir, "feeds.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return out_path


def verify_sitemap_urls_have_https(sitemap_path):
    """68. Memeriksa apakah semua tag <loc> dalam sitemap sudah memakai skema HTTPS."""
    if not sitemap_path or not os.path.exists(sitemap_path):
        return False
    with open(sitemap_path, "r", encoding="utf-8") as f:
        locs = re.findall(r"<loc>(.*?)</loc>", f.read())
    return all(u.startswith("https://") for u in locs) if locs else True


def count_urls_in_sitemap(sitemap_path):
    """69. Menghitung jumlah total URL di dalam file sitemap XML."""
    if not sitemap_path or not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        return len(re.findall(r"<loc>.*?</loc>", f.read()))


def remove_duplicate_urls_from_sitemap(sitemap_path):
    """70. Menghapus entri <url> duplikat di dalam sitemap.xml agar tidak memicu duplikasi di GSC."""
    if not sitemap_path or not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    blocks = re.findall(r"<url>.*?</url>", content, flags=re.DOTALL)
    seen = set()
    kept = []
    removed = 0
    for blk in blocks:
        m = re.search(r"<loc>(.*?)</loc>", blk)
        loc = m.group(1).strip() if m else blk
        if loc in seen:
            removed += 1
        else:
            seen.add(loc)
            kept.append("  " + blk.strip())
    if removed > 0:
        xml_doc = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
            + "\n".join(kept)
            + "\n</urlset>\n"
        )
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(xml_doc)
    return removed


# [Group H: URL Hygiene, Canonicalization & Redirect Safety (71-80)]

def is_clean_seo_slug(slug):
    """71. Memeriksa apakah slug file artikel bersih (hanya huruf kecil, angka, dan tanda hubung)."""
    return bool(re.match(r"^[a-z0-9-]+(?:\.html)?$", str(slug or "")))


def sanitize_filename_slug(text, max_len=65):
    """72. Membuat slug URL bersih yang aman untuk sistem file Windows/Linux & ramah Google SERP."""
    s = re.sub(r"[^a-zA-Z0-9\s-]", "", str(text or "")).lower()
    s = re.sub(r"[\s-]+", "-", s).strip("-")
    return (s[:max_len].strip("-") or "news-item")


def normalize_canonical_url(url):
    """73. Menormalkan URL kanonis (menghapus trailing space, fragment #, dan parameter tracking)."""
    u = strip_tracking_params(str(url or "").strip())
    return u.split("#", 1)[0]


def detect_redirect_or_shortener_domain(url):
    """74. Mendeteksi domain pemendek URL (bit.ly, t.co, tinyurl) yang sebaiknya dihindari sebagai sumber utama."""
    host = urlparse(str(url or "")).netloc.lower()
    shorteners = {"bit.ly", "t.co", "tinyurl.com", "goo.gl", "ow.ly", "buff.ly", "is.gd"}
    return host in shorteners


def strip_session_and_anchor_fragments(url):
    """75. Menghapus parameter sesi umum (PHPSESSID, jsessionid) dan fragment # dari URL."""
    u = re.sub(r"([?&])(PHPSESSID|jsessionid|sid)=[^&]*", r"\1", str(url or ""), flags=re.IGNORECASE)
    u = re.sub(r"[?&]+$", "", u).replace("?&", "?")
    return u.split("#", 1)[0]


def verify_relative_links_exist(html_content, base_dir=OUTPUT_DIR):
    """76. Memeriksa apakah tautan file lokal relatif (.html) benar-benar ada di disk (anti broken link 404)."""
    if not html_content:
        return []
    missing = []
    for href in re.findall(r'href=["\']([^"\']+\.html)["\']', html_content):
        if href.startswith(("http://", "https://", "../")):
            continue
        target = os.path.join(base_dir, href)
        if not os.path.exists(target):
            missing.append(href)
    return deduplicate_urls_preserve_order(missing)


def build_redirects_file_for_static_hosts():
    """77. Membuat file _redirects standar (Netlify/Cloudflare Pages) agar /home & /news diarahkan bersih ke /index.html."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    content = (
        "/home /index.html 301\n"
        "/news /today.html 301\n"
        "/rss /feed.xml 301\n"
        "/sitemap /sitemapindex.xml 301\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "_redirects")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return out_path


def generate_htaccess_seo_rules():
    """78. Membuat .htaccess dasar (kompresi GZIP + Cache-Control) untuk kompatibilitas hosting Apache."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    content = (
        "AddDefaultCharset UTF-8\n"
        "<IfModule mod_deflate.c>\n"
        "  AddOutputFilterByType DEFLATE text/html text/plain text/xml application/xml application/json\n"
        "</IfModule>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, ".htaccess")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return out_path


def enforce_lowercase_internal_hrefs(html_content):
    """79. Memastikan href internal lokal konsisten huruf kecil untuk mencegah duplikasi case-sensitive di server Linux."""
    if not html_content:
        return html_content

    def _lower(m):
        val = m.group(1)
        if val.startswith(("http://", "https://", "#", "mailto:")):
            return m.group(0)
        return f'href="{val.lower()}"'

    return re.sub(r'href="([^"]+)"', _lower, html_content)


def check_url_length_within_seo_limit(url, max_len=120):
    """80. Memastikan panjang URL relatif/absolut tetap ringkas dan ramah SEO (< max_len)."""
    return len(str(url or "")) <= int(max_len)


# [Group I: Accessibility (a11y) & Semantic HTML Signals (81-90)]

def ensure_html_lang_attribute(html_content, lang="en"):
    """81. Memastikan tag <html> memiliki atribut lang='en' untuk sinyal bahasa Google & screen reader."""
    if not html_content:
        return html_content
    if re.search(r"<html\b[^>]*\blang=", html_content, flags=re.IGNORECASE):
        return html_content
    return re.sub(r"<html\b", f'<html lang="{escape_html_text(lang)}"', html_content, count=1, flags=re.IGNORECASE)


def ensure_main_landmark_wrapper(html_content):
    """82. Memeriksa apakah halaman memiliki elemen semantik <main> atau container utama yang teridentifikasi."""
    return "<main" in str(html_content or "").lower() or 'class="article-wrapper"' in str(html_content or "")


def add_aria_labels_to_nav_links(html_content):
    """83. Menambahkan aria-label pada link navigasi kembali ke beranda jika belum tersedia."""
    if not html_content or 'aria-label="Back to Home"' in html_content:
        return html_content
    return html_content.replace('class="back-link"', 'class="back-link" aria-label="Back to Home"', 1)


def ensure_heading_hierarchy_order(html_content):
    """84. Mengonversi tag <h4> yatim menjadi <h3> bila halaman tidak memiliki <h3> agar hirarki heading berurutan."""
    if not html_content:
        return html_content
    low = html_content.lower()
    if "<h4" in low and "<h3" not in low:
        html_content = re.sub(r"<h4(\b[^>]*)>", r"<h3\1>", html_content, flags=re.IGNORECASE)
        html_content = re.sub(r"</h4>", "</h3>", html_content, flags=re.IGNORECASE)
    return html_content


def add_skip_to_content_link(html_content):
    """85. Menambahkan tautan aksesibilitas tersembunyi 'Skip to main content' tepat setelah <body>."""
    if not html_content or "Skip to main content" in html_content or "<body>" not in html_content:
        return html_content
    skip = (
        '<body>\n'
        '    <a href="#articleGrid" style="position:absolute;left:-9999px;top:auto;width:1px;height:1px;overflow:hidden;">Skip to main content</a>'
    )
    if 'id="articleGrid"' not in html_content:
        skip = (
            '<body>\n'
            '    <a href="#mainContent" style="position:absolute;left:-9999px;top:auto;width:1px;height:1px;overflow:hidden;">Skip to main content</a>'
        )
    return html_content.replace("<body>", skip, 1)


def validate_button_accessible_names(html_content):
    """86. Memeriksa apakah terdapat tombol <button> kosong tanpa teks maupun aria-label."""
    if not html_content:
        return 0
    soup = BeautifulSoup(html_content, "html.parser")
    empty = 0
    for btn in soup.find_all("button"):
        if not btn.get_text(strip=True) and not btn.get("aria-label") and not btn.get("title"):
            empty += 1
    return empty


def ensure_links_have_non_empty_text(html_content):
    """87. Menghitung tautan <a> tanpa teks maupun aria-label (indikator UX/SEO audit)."""
    if not html_content:
        return 0
    soup = BeautifulSoup(html_content, "html.parser")
    empty = 0
    for a in soup.find_all("a"):
        if not a.get_text(strip=True) and not a.find("img") and not a.get("aria-label"):
            empty += 1
    return empty


def add_table_caption_or_scope_attrs(html_content):
    """88. Menambahkan atribut scope='col' pada tag <th> tabel di artikel agar mudah diparse Google Featured Snippets."""
    if not html_content or "<th" not in html_content.lower():
        return html_content
    return re.sub(r"<th(?![^>]*\bscope=)([^>]*)>", r'<th scope="col"\1>', html_content, flags=re.IGNORECASE)


def ensure_noscript_fallback_notice(html_content):
    """89. Menambahkan tag <noscript> ramah pengguna & crawler bila JavaScript dinonaktifkan."""
    if not html_content or "<noscript>" in html_content or "</body>" not in html_content:
        return html_content
    notice = '    <noscript><div style="padding:12px;text-align:center;background:#fef3c7;color:#92400e;">JavaScript is disabled. Browse all articles directly via <a href="sitemap.html">HTML Sitemap</a> or <a href="today.html">Today\'s News</a>.</div></noscript>\n</body>'
    return notice.join(html_content.rsplit("</body>", 1))


def check_semantic_html_compliance(html_content):
    """90. Mengembalikan ringkasan kepatuhan semantik HTML dasar (lang, title, h1, canonical, description)."""
    low = str(html_content or "").lower()
    return {
        "has_lang": 'lang="en"' in low,
        "has_title": "<title>" in low,
        "single_h1": low.count("<h1") == 1,
        "has_canonical": 'rel="canonical"' in low,
        "has_meta_desc": 'name="description"' in low,
    }


# [Group J: Crawl Diagnostics, Freshness Telemetry & Build Verification (91-100)]

def compute_site_freshness_ratio(rows, hours=24):
    """91. Menghitung persentase artikel di situs yang terbit dalam N jam terakhir."""
    if not rows:
        return 0.0
    cutoff = now_utc() - timedelta(hours=float(hours))
    fresh = 0
    for r in rows:
        dt = parse_to_utc(r[4])
        if dt is not None and dt >= cutoff:
            fresh += 1
    return round((fresh / len(rows)) * 100, 2)


def compute_hourly_publish_velocity(rows):
    """92. Menghitung rata-rata jumlah artikel per jam dalam 24 jam terakhir."""
    cutoff = now_utc() - timedelta(hours=24)
    recent = sum(1 for r in rows if (parse_to_utc(r[4]) and parse_to_utc(r[4]) >= cutoff))
    return round(recent / 24.0, 2)


def detect_stale_html_files_on_disk(valid_rel_paths):
    """93. Mendeteksi file HTML yatim di folder /artikel/ yang tidak terdaftar dalam daftar URL aktif."""
    art_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    if not os.path.exists(art_dir):
        return []
    valid_names = {os.path.basename(p) for p in (valid_rel_paths or [])}
    return [f for f in os.listdir(art_dir) if f.endswith(".html") and f not in valid_names]


def generate_crawl_budget_summary_json(total_pages, single_urls, hub_urls, tag_urls, source_urls):
    """94. Menyimpan crawl_budget.json berisi alokasi URL indexable vs paginated noindex."""
    payload = {
        "updated_at": format_iso_local(now_local()),
        "indexable_articles": len(single_urls or []),
        "indexable_topic_hubs": len(hub_urls or []),
        "indexable_tag_hubs": len(tag_urls or []),
        "indexable_source_hubs": len(source_urls or []),
        "paginated_archive_pages": max(0, int(total_pages or 1) - 1),
    }
    out_path = os.path.join(OUTPUT_DIR, "crawl_budget.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return payload


def generate_indexability_matrix_csv(rows, out_path=None):
    """95. Mengekspor laporan indexability_matrix.csv (ID, kategori, jumlah kata, Discover-ready) untuk audit cepat."""
    target = out_path or os.path.join(OUTPUT_DIR, "indexability_matrix.csv")
    with open(target, "w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["id", "category", "word_count", "discover_eligible", "url"])
        for r in list(rows)[:500]:
            aid, judul, konten, gambar, _, _, _ = r
            _, wc, _ = calculate_read_time(konten)
            elig = generate_google_discover_eligibility_check(judul, wc, validate_image_url(gambar))
            writer.writerow([aid, detect_category(judul), wc, elig, get_article_abs_url(judul, aid)])
    return target


def verify_all_jsonld_pages_sample(sample_paths):
    """96. Memeriksa sampel file HTML hasil build apakah semua memiliki JSON-LD valid dan semantic compliance OK."""
    results = {}
    for p in sample_paths or []:
        if not os.path.exists(p):
            results[p] = False
            continue
        with open(p, "r", encoding="utf-8") as f:
            content = f.read()
        comp = check_semantic_html_compliance(content)
        results[os.path.basename(p)] = all(comp.values()) and ("application/ld+json" in content)
    return results


def check_robots_txt_blocks_nothing_critical(robots_path=None):
    """97. Memastikan robots.txt tidak secara tidak sengaja memblokir root '/', '/artikel/', atau '/sitemap.xml'."""
    target = robots_path or os.path.join(OUTPUT_DIR, "robots.txt")
    if not os.path.exists(target):
        return False
    with open(target, "r", encoding="utf-8") as f:
        txt = f.read()
    forbidden = ("Disallow: /\n", "Disallow: /artikel", "Disallow: /sitemap")
    return not any(bad in txt for bad in forbidden)


def audit_meta_description_uniqueness(rows):
    """98. Menghitung rasio keunikan judul/deskripsi artikel (0-100%) untuk menghindari duplikasi meta SERP."""
    if not rows:
        return 100.0
    unique_titles = {str(r[1]).strip().lower() for r in rows}
    return round((len(unique_titles) / len(rows)) * 100, 2)


def generate_master_seo_checklist_markdown():
    """99. Menghasilkan ringkasan status SEO teknis situs dalam format Markdown (seo_status.md)."""
    items = [
        ("index.html", os.path.exists(os.path.join(OUTPUT_DIR, "index.html"))),
        ("today.html", os.path.exists(os.path.join(OUTPUT_DIR, "today.html"))),
        ("timeline.html", os.path.exists(os.path.join(OUTPUT_DIR, "timeline.html"))),
        ("sitemap.xml", os.path.exists(os.path.join(OUTPUT_DIR, "sitemap.xml"))),
        ("news-sitemap.xml", os.path.exists(os.path.join(OUTPUT_DIR, "news-sitemap.xml"))),
        ("robots.txt", check_robots_txt_blocks_nothing_critical()),
        ("feed.xml", os.path.exists(os.path.join(OUTPUT_DIR, "feed.xml"))),
        ("sw.js", os.path.exists(os.path.join(OUTPUT_DIR, "sw.js"))),
    ]
    lines = [f"# SEO Build Status ({format_iso_local(now_local())})", ""]
    for name, ok in items:
        lines.append(f"- [{'x' if ok else ' '}] `{name}`")
    out_path = os.path.join(OUTPUT_DIR, "seo_status.md")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return out_path


def run_full_seo_indexing_suite(all_rows, total_pages, single_article_urls, category_urls, hub_urls, tag_urls):
    """100. Orkestrator utama yang menjalankan seluruh halaman pendukung, feed discovery, sitemap ekstra, kompresi, dan audit SEO."""
    all_cats = ["All"] + list(CATEGORY_RULES.keys()) + ["General"]
    source_urls = build_source_archive_pages(all_rows, min_articles=3, max_sources=20)
    timeline_url = build_hourly_timeline_index_page(all_rows)
    privacy_urls = generate_privacy_and_terms_pages()
    contact_url = generate_contact_page()
    authors_url = generate_editorial_team_page()

    cat_sm = generate_category_sitemaps(all_rows)
    trust_sm = generate_video_or_rich_media_sitemap_stub()
    append_extra_urls_to_sitemap(source_urls + [timeline_url, contact_url, authors_url] + privacy_urls)
    remove_duplicate_urls_from_sitemap(os.path.join(OUTPUT_DIR, "sitemap.xml"))

    generate_service_worker_cache_stub()
    generate_rss_category_index_opml(all_cats)
    build_rss_discovery_json_manifest(all_cats)
    build_redirects_file_for_static_hosts()
    generate_htaccess_seo_rules()

    for sm_name in ("sitemap.xml", "news-sitemap.xml", "image-sitemap.xml", cat_sm, trust_sm):
        sm_path = os.path.join(OUTPUT_DIR, sm_name)
        if os.path.exists(sm_path) and validate_xml_well_formedness(sm_path):
            compress_sitemap_gzip(sm_path)

    freshness_pct = compute_site_freshness_ratio(all_rows, hours=24)
    velocity = compute_hourly_publish_velocity(all_rows)
    desc_unique_pct = audit_meta_description_uniqueness(all_rows)
    generate_crawl_budget_summary_json(total_pages, single_article_urls, hub_urls, tag_urls, source_urls)
    generate_indexability_matrix_csv(all_rows)
    generate_master_seo_checklist_markdown()

    return {
        "source_hubs": source_urls,
        "timeline_url": timeline_url,
        "extra_sitemaps": [cat_sm, trust_sm],
        "freshness_24h_pct": freshness_pct,
        "hourly_velocity": velocity,
        "title_uniqueness_pct": desc_unique_pct,
    }


def scrape_massive_rss(batch_size=DEFAULT_BATCH_SIZE):
    if not os.path.exists(RSS_FILE):
        print(f"[ERROR] File {RSS_FILE} tidak ditemukan!")
        return

    init_db()
    loaded = load_keywords(KEYWORDS_FILE)
    if isinstance(loaded, tuple) and len(loaded) == 2 and isinstance(loaded[1], int):
        (_, kw_bundle), total_kw = loaded
    else:
        kw_bundle, total_kw = None, 0

    if os.path.exists(KEYWORDS_FILE):
        print(f"[*] Keyword Filter Aktif   : {total_kw} keyword unik dari {KEYWORDS_FILE}")
    else:
        print(f"[*] Keyword Filter         : Nonaktif ({KEYWORDS_FILE} tidak ada, memproses semua artikel)")

    all_rss_urls = []
    seen_rss = set()
    with open(RSS_FILE, "r", encoding="utf-8") as f:
        for line in f:
            raw_u = line.strip()
            if not raw_u or raw_u.startswith("#"):
                continue
            norm_u = normalize_feed_url(raw_u)
            if norm_u and norm_u not in seen_rss:
                seen_rss.add(norm_u)
                all_rss_urls.append(norm_u)

    total_clean_rss = len(all_rss_urls)
    reset_checkpoint_if_completed(total_clean_rss)
    batch_urls, start_idx, end_idx = get_rss_batch(all_rss_urls, batch_size=batch_size)

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT judul, konten FROM artikel ORDER BY id DESC LIMIT 1000")
    recent_rows = cur.fetchall()
    shared_titles = [r[0] for r in recent_rows]
    shared_hashes = {compute_content_hash(r[1]) for r in recent_rows if r[1]}
    conn.close()
    shared_links = load_existing_links_set(DB_PATH)

    print(f"[*] Target Domain Otomatis : {BASE_URL}")
    print(f"[*] Filter Usia Artikel    : Maks {MAX_ARTICLE_AGE_HOURS} jam | Hanya Hari Ini: {ONLY_TODAY} (UTC{LOCAL_TZ_OFFSET_HOURS:+d}) | Bahasa: English Only")
    print(f"[*] Total RSS Dibaca       : {total_clean_rss}")
    print(f"[*] Memproses Batch RSS    : urutan {start_idx + 1} s/d {end_idx} ({len(batch_urls)} feed)")
    print(f"[*] Batas Waktu Aman       : {MAX_RUNTIME_MINUTES} menit (cadangan build+push {SCRAPE_RESERVE_MINUTES} menit)\n")

    run_start = time.monotonic()
    scrape_budget_sec = max(60, (MAX_RUNTIME_MINUTES - SCRAPE_RESERVE_MINUTES) * 60)
    scrape_deadline = run_start + scrape_budget_sec

    total_baru = 0
    total_duplikat = 0
    processed_in_batch = 0
    timed_out_early = False
    chunk_size = 50

    with ThreadPoolExecutor(max_workers=10) as executor:
        for offset in range(0, len(batch_urls), chunk_size):
            if time.monotonic() >= scrape_deadline:
                timed_out_early = True
                print(f"\n[TIMEOUT GUARD] Batas waktu scraping tercapai ({round((time.monotonic() - run_start)/60, 1)} menit). Berhenti aman untuk generate HTML & push!")
                break
            sub_batch = batch_urls[offset : offset + chunk_size]
            futures = {
                executor.submit(process_single_feed, url, kw_bundle, shared_titles, shared_hashes, shared_links, scrape_deadline): url
                for url in sub_batch
            }
            for future in as_completed(futures):
                feed_url = futures[future]
                try:
                    b, d = future.result()
                    total_baru += b
                    total_duplikat += d
                    if b == 0 and d == 0:
                        log_dead_feed(feed_url, "0 entries parsed")
                except Exception as err:
                    log_dead_feed(feed_url, str(err))
            processed_in_batch += len(sub_batch)
            if processed_in_batch % 200 == 0:
                save_checkpoint(start_idx + processed_in_batch, total_clean_rss)

    actual_end_idx = start_idx + processed_in_batch
    save_checkpoint(actual_end_idx, total_clean_rss)
    progress_pct = get_checkpoint_progress_percent(all_rss_urls)

    print("\n" + "=" * 45)
    status_label = "BERHENTI AMAN (TIME BUDGET)" if timed_out_early else "SELESAI PEMANENAN BATCH"
    print(f"[{status_label} {start_idx + 1}-{actual_end_idx}] ({progress_pct}%)")
    print(f" - Artikel Baru  : {total_baru}")
    print(f" - Duplikat/Eksis: {total_duplikat}")
    print("=" * 45)

    purged_dups = purge_duplicate_articles_in_db(DB_PATH)
    if purged_dups:
        print(f"🧹 Menghapus {purged_dups} duplikat judul di database")

    purged_stale = purge_stale_articles_by_age(DB_PATH, max_age_hours=DB_RETENTION_HOURS, min_keep=20)
    if purged_stale:
        print(f"🧹 Menghapus {purged_stale} artikel kedaluwarsa (> {DB_RETENTION_HOURS} jam)")

    purged_old = purge_old_articles_from_db(DB_PATH, keep_latest=MAX_DB_ARTICLES)
    if purged_old:
        print(f"🧹 Menghapus {purged_old} artikel lama melebihi batas {MAX_DB_ARTICLES}")

    print("\n[*] Generate Halaman Tunggal, Kategori & Katalog Paginasi (Max 200 per halaman)...")
    total_pages, single_article_urls, category_urls = export_paginated_files()

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    all_rows = sort_rows_by_newest_publish(cur.fetchall())
    conn.close()

    removed_orphans = cleanup_orphan_html_files([r[0] for r in all_rows])
    if removed_orphans:
        print(f"🧹 Membersihkan {removed_orphans} file HTML yatim di /{ARTIKEL_DIR}/")

    stats = generate_category_stats_summary(all_rows)

    print("\n[*] Generate sitemap.xml, robots.txt, JSON API, multi-channel feeds & reports...")
    generate_rss_xsl_stylesheet()
    generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls)

    export_opml_subscriptions(all_rss_urls)
    generate_atom_feed(all_rows)
    generate_google_news_sitemap(all_rows, hours=NEWS_SITEMAP_HOURS)
    generate_image_sitemap(all_rows)
    generate_html_sitemap_page(all_rows)
    today_url = generate_daily_breaking_digest_page(all_rows)
    hub_urls = build_pillar_topic_hubs(all_rows, min_articles=5, max_hubs=25)
    tag_urls = build_tag_landing_pages(all_rows, min_articles=3, max_tags=20)
    eeat_urls = generate_eeat_trust_pages()
    append_extra_urls_to_sitemap([today_url] + hub_urls + tag_urls + eeat_urls)
    # remove_noindex_urls_from_sitemap()  # dinonaktifkan agar halaman pagination & lainnya tetap di sitemap.xml
    sync_lastmod_dates_in_sitemap(all_rows)
    validate_sitemap_urls_limit()
    generate_default_favicon_ico()
    generate_nojekyll_and_cache_headers()
    generate_security_and_ads_txt_files()
    generate_firebase_headers_config()
    generate_llms_txt(all_rows)
    generate_indexnow_key_file()

    seo_audit = generate_seo_audit_report_json(all_rows, single_article_urls, category_urls, hub_urls, tag_urls)
    suite_stats = run_full_seo_indexing_suite(all_rows, total_pages, single_article_urls, category_urls, hub_urls, tag_urls)
    sitemap_shards = split_large_sitemap_if_needed("sitemap.xml", max_per_file=10000)
    generate_sitemap_index(sitemap_shards + ["news-sitemap.xml", "image-sitemap.xml"] + suite_stats.get("extra_sitemaps", []))

    homepage_and_new_urls = [f"{BASE_URL}/", f"{BASE_URL}/index.html", today_url, suite_stats.get("timeline_url", "")] + single_article_urls[:100] + hub_urls[:25] + tag_urls[:15]
    ping_websub_all_feeds(["feed.xml", "atom.xml"])
    ping_indexnow(homepage_and_new_urls)
    ping_google_indexing_api([f"{BASE_URL}/", f"{BASE_URL}/index.html", today_url] + single_article_urls[:50])
    prune_dead_feeds_log()
    build_rss_health_summary_json(total_clean_rss, total_baru, total_duplikat)
    repo_mb = enforce_repo_total_size_budget(max_total_mb=450)
    top_feed_domains = summarize_feed_domains(all_rss_urls, top_n=5)
    health = verify_build_health()
    total_db = count_database_articles(DB_PATH)
    append_build_history_log({
        "batch_start": start_idx + 1,
        "batch_end": actual_end_idx,
        "total_feeds": total_clean_rss,
        "new_articles": total_baru,
        "duplicates": total_duplikat,
        "total_db_articles": total_db,
        "discover_eligible": seo_audit.get("discover_eligible_articles", 0),
        "freshness_24h_pct": suite_stats.get("freshness_24h_pct", 0),
        "hourly_velocity": suite_stats.get("hourly_velocity", 0),
        "repo_size_mb": repo_mb,
        "stopped_early_by_time_budget": timed_out_early,
    })
    print(f"🩺 Health Check Build: {health} | Total DB: {total_db} | Discover-Ready: {seo_audit.get('discover_eligible_articles', 0)} | Fresh 24h: {suite_stats.get('freshness_24h_pct', 0)}% | Top Feeds: {top_feed_domains}")

    write_github_step_summary(
        f"## Portal Build Summary\n"
        f"- **Batch RSS**: {start_idx + 1}-{actual_end_idx} / {total_clean_rss} ({progress_pct}%)\n"
        f"- **Artikel Baru**: {total_baru}\n"
        f"- **Duplikat/Eksis**: {total_duplikat}\n"
        f"- **Total Artikel DB**: {total_db}\n"
        f"- **Kategori**: {stats.get('by_category', {})}\n"
    )

    print("\n" + "=" * 45)
    print("[SELESAI] Proses build selesai dengan sukses!")
    print("=" * 45)


if __name__ == "__main__":
    scrape_massive_rss()
