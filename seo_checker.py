#!/usr/bin/env python3
"""
SEO Checker - Scansiona un dominio per trovare pagine con title o meta description mancanti.
Segue sia link follow che nofollow. Supporta sitemap.xml. Genera un report dettagliato.

Uso:
    python3 seo_checker.py https://esempio.com
    python3 seo_checker.py https://esempio.com --sitemap --max-pages 0
    python3 seo_checker.py https://esempio.com --sitemap --max-pages 500 --workers 10 --delay 0.3
"""

import argparse
import csv
import json
import re
import sys
import time
import logging
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from threading import Lock
from urllib.parse import urljoin, urlparse, urldefrag
from urllib.robotparser import RobotFileParser

import requests
import cloudscraper
from bs4 import BeautifulSoup


# ── Configurazione logging ──────────────────────────────────────────────────

LOG_FORMAT = "%(asctime)s [%(levelname)s] %(message)s"
DATE_FORMAT = "%Y-%m-%d %H:%M:%S"


def setup_logging(log_file: str) -> logging.Logger:
    logger = logging.getLogger("seo_checker")
    logger.setLevel(logging.INFO)

    fh = logging.FileHandler(log_file, encoding="utf-8")
    fh.setLevel(logging.INFO)
    fh.setFormatter(logging.Formatter(LOG_FORMAT, DATE_FORMAT))

    ch = logging.StreamHandler()
    ch.setLevel(logging.INFO)
    ch.setFormatter(logging.Formatter(LOG_FORMAT, DATE_FORMAT))

    logger.addHandler(fh)
    logger.addHandler(ch)
    return logger


# ── Colori terminale ────────────────────────────────────────────────────────

class C:
    RED = "\033[91m"
    YELLOW = "\033[93m"
    GREEN = "\033[92m"
    CYAN = "\033[96m"
    BOLD = "\033[1m"
    DIM = "\033[2m"
    RESET = "\033[0m"


# ── Classi principali ──────────────────────────────────────────────────────

class PageResult:
    """Risultato dell'analisi SEO di una singola pagina."""

    def __init__(self, url: str):
        self.url = url
        self.status_code = None
        self.title = None
        self.meta_description = None
        self.title_length = 0
        self.description_length = 0
        self.h1 = None
        self.h1_count = 0
        self.canonical = None
        self.robots_meta = None
        self.og_title = None
        self.og_description = None
        self.links_follow = []
        self.links_nofollow = []
        self.issues = []
        self.error = None

    @property
    def has_issues(self) -> bool:
        return len(self.issues) > 0


class SEOCrawler:
    """Crawler SEO che scansiona un dominio e verifica title/description."""

    SKIP_EXTENSIONS = {
        ".pdf", ".jpg", ".jpeg", ".png", ".gif", ".svg", ".webp", ".avif",
        ".mp3", ".mp4", ".avi", ".mov", ".wmv", ".flv", ".webm",
        ".zip", ".rar", ".tar", ".gz", ".7z",
        ".doc", ".docx", ".xls", ".xlsx", ".ppt", ".pptx",
        ".css", ".js", ".json", ".xml", ".rss", ".atom",
        ".ico", ".woff", ".woff2", ".ttf", ".eot", ".otf",
    }

    USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"

    def __init__(
        self,
        start_url: str,
        max_pages: int = 0,
        workers: int = 5,
        delay: float = 0.3,
        timeout: int = 15,
        respect_robots: bool = True,
        use_sitemap: bool = False,
        follow_links: bool = True,
        log_file: str = None,
    ):
        parsed = urlparse(start_url)
        if not parsed.scheme:
            start_url = "https://" + start_url
            parsed = urlparse(start_url)

        self.start_url = self._normalize_url(start_url)
        self.domain = parsed.netloc
        self.scheme = parsed.scheme
        self.base_url = f"{parsed.scheme}://{parsed.netloc}"
        self.max_pages = max_pages  # 0 = illimitato
        self.workers = workers
        self.delay = delay
        self.timeout = timeout
        self.respect_robots = respect_robots
        self.use_sitemap = use_sitemap
        self.follow_links = follow_links

        # Stato del crawl
        self.visited = set()
        self.queue = deque()
        self.results = []
        self.lock = Lock()

        # Timestamp per il nome dei file
        self.timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        domain_clean = self.domain.replace(".", "_").replace(":", "_")

        if log_file is None:
            log_file = f"seo_report_{domain_clean}_{self.timestamp}.log"
        self.log_file = log_file
        self.csv_file = f"seo_report_{domain_clean}_{self.timestamp}.csv"
        self.json_file = f"seo_report_{domain_clean}_{self.timestamp}.json"

        self.logger = setup_logging(self.log_file)

        # Session HTTP con cloudscraper (bypassa Cloudflare)
        self.session = cloudscraper.create_scraper(
            browser={"browser": "chrome", "platform": "windows", "desktop": True},
        )
        self.session.headers.update({
            "Accept-Language": "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7",
        })

        # Robots.txt
        self.robot_parser = None
        if self.respect_robots:
            self._load_robots()

    # ── Robots.txt ──────────────────────────────────────────────────────────

    def _load_robots(self):
        """Carica e parsa il robots.txt del dominio tramite cloudscraper."""
        robots_url = f"{self.base_url}/robots.txt"
        self.robot_parser = RobotFileParser()
        self.robot_parser.set_url(robots_url)
        try:
            resp = self.session.get(robots_url, timeout=self.timeout)
            if resp.status_code == 200:
                self.robot_parser.parse(resp.text.splitlines())
                self.logger.info(f"robots.txt caricato da {robots_url}")
            else:
                self.logger.warning(f"robots.txt non trovato (HTTP {resp.status_code})")
                self.robot_parser = None
        except Exception as e:
            self.logger.warning(f"Impossibile caricare robots.txt: {e}")
            self.robot_parser = None

    def _is_allowed(self, url: str) -> bool:
        if not self.robot_parser:
            return True
        try:
            return self.robot_parser.can_fetch("*", url)
        except Exception:
            return True

    # ── Sitemap ─────────────────────────────────────────────────────────────

    def _load_sitemap(self):
        """Scarica e parsa la sitemap.xml (supporta sitemap index)."""
        sitemap_url = f"{self.base_url}/sitemap.xml"
        self.logger.info(f"Scaricamento sitemap da {sitemap_url}...")

        all_urls = set()
        sitemaps_to_process = [sitemap_url]
        processed_sitemaps = set()

        while sitemaps_to_process:
            sm_url = sitemaps_to_process.pop(0)
            if sm_url in processed_sitemaps:
                continue
            processed_sitemaps.add(sm_url)

            try:
                resp = self.session.get(sm_url, timeout=self.timeout)
                if resp.status_code != 200:
                    self.logger.warning(f"  Sitemap {sm_url}: HTTP {resp.status_code}")
                    continue

                soup = BeautifulSoup(resp.text, "lxml-xml")

                # Sitemap index: contiene <sitemap><loc>...</loc></sitemap>
                sub_sitemaps = soup.find_all("sitemap")
                if sub_sitemaps:
                    for sm in sub_sitemaps:
                        loc = sm.find("loc")
                        if loc:
                            sitemaps_to_process.append(loc.text.strip())
                    self.logger.info(f"  Sitemap index: {len(sub_sitemaps)} sub-sitemap trovate ({len(processed_sitemaps)-1} processate...)")
                    continue

                # Sitemap normale: contiene <url><loc>...</loc></url>
                url_tags = soup.find_all("url")
                count = 0
                for url_tag in url_tags:
                    loc = url_tag.find("loc")
                    if loc:
                        page_url = self._normalize_url(loc.text.strip())
                        if self._should_crawl(page_url):
                            all_urls.add(page_url)
                            count += 1

                if count > 0:
                    self.logger.info(f"  {sm_url}: {count} URL")

            except Exception as e:
                self.logger.warning(f"  Errore sitemap {sm_url}: {e}")

            time.sleep(0.1)  # Rate limit per le sitemap

        self.logger.info(f"Sitemap completata: {len(all_urls)} URL uniche trovate")
        return all_urls

    # ── URL utilities ───────────────────────────────────────────────────────

    def _should_crawl(self, url: str) -> bool:
        parsed = urlparse(url)

        if parsed.netloc and parsed.netloc != self.domain:
            return False
        if not parsed.path and parsed.fragment:
            return False

        path_lower = parsed.path.lower()
        for ext in self.SKIP_EXTENSIONS:
            if path_lower.endswith(ext):
                return False

        if parsed.scheme and parsed.scheme not in ("http", "https"):
            return False

        if not self._is_allowed(url):
            return False

        return True

    def _normalize_url(self, url: str) -> str:
        url, _ = urldefrag(url)
        parsed = urlparse(url)

        path = parsed.path or "/"
        if path != "/" and path.endswith("/"):
            path = path.rstrip("/")

        normalized = f"{parsed.scheme}://{parsed.netloc}{path}"
        if parsed.query:
            normalized += f"?{parsed.query}"

        return normalized

    def _extract_links(self, soup: BeautifulSoup, page_url: str) -> tuple:
        follow_links = []
        nofollow_links = []

        for a_tag in soup.find_all("a", href=True):
            href = a_tag["href"].strip()

            if not href or href.startswith(("javascript:", "mailto:", "tel:", "#")):
                continue

            full_url = urljoin(page_url, href)
            full_url = self._normalize_url(full_url)

            if not self._should_crawl(full_url):
                continue

            rel = a_tag.get("rel", [])
            if isinstance(rel, str):
                rel = rel.split()

            if "nofollow" in rel:
                nofollow_links.append(full_url)
            else:
                follow_links.append(full_url)

        return follow_links, nofollow_links

    # ── Analisi pagina ──────────────────────────────────────────────────────

    def _analyze_page(self, url: str) -> PageResult:
        result = PageResult(url)

        try:
            resp = self.session.get(url, timeout=self.timeout, allow_redirects=True)
            result.status_code = resp.status_code

            content_type = resp.headers.get("Content-Type", "")
            if "text/html" not in content_type and "application/xhtml" not in content_type:
                result.error = f"Non e' HTML: {content_type}"
                return result

            if resp.status_code >= 400:
                result.issues.append(f"HTTP {resp.status_code}")
                result.error = f"HTTP {resp.status_code}"
                return result

            soup = BeautifulSoup(resp.text, "lxml")

            # Title
            title_tag = soup.find("title")
            if title_tag and title_tag.string:
                result.title = title_tag.string.strip()
                result.title_length = len(result.title)

            # Meta Description
            meta_desc = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
            if meta_desc and meta_desc.get("content"):
                result.meta_description = meta_desc["content"].strip()
                result.description_length = len(result.meta_description)

            # H1
            h1_tags = soup.find_all("h1")
            result.h1_count = len(h1_tags)
            if h1_tags:
                result.h1 = h1_tags[0].get_text(strip=True)

            # Canonical
            canonical = soup.find("link", attrs={"rel": "canonical"})
            if canonical:
                result.canonical = canonical.get("href", "").strip()

            # Meta Robots
            robots_meta = soup.find("meta", attrs={"name": re.compile(r"^robots$", re.I)})
            if robots_meta:
                result.robots_meta = robots_meta.get("content", "").strip()

            # Open Graph
            og_title = soup.find("meta", attrs={"property": "og:title"})
            if og_title:
                result.og_title = og_title.get("content", "").strip()

            og_desc = soup.find("meta", attrs={"property": "og:description"})
            if og_desc:
                result.og_description = og_desc.get("content", "").strip()

            # Estrai link
            result.links_follow, result.links_nofollow = self._extract_links(soup, url)

            # Identifica problemi
            self._check_issues(result)

        except requests.Timeout:
            result.error = "Timeout"
            result.issues.append("Timeout nella richiesta")
        except requests.ConnectionError:
            result.error = "Connessione fallita"
            result.issues.append("Connessione fallita")
        except Exception as e:
            result.error = str(e)
            result.issues.append(f"Errore: {e}")

        return result

    def _check_issues(self, result: PageResult):
        # Title
        if not result.title:
            result.issues.append("TITLE MANCANTE")
        elif result.title_length < 10:
            result.issues.append(f"Title troppo corto ({result.title_length} car.)")
        elif result.title_length > 60:
            result.issues.append(f"Title troppo lungo ({result.title_length} car.)")

        # Meta description
        if not result.meta_description:
            result.issues.append("META DESCRIPTION MANCANTE")
        elif result.description_length < 50:
            result.issues.append(f"Meta description troppo corta ({result.description_length} car.)")
        elif result.description_length > 160:
            result.issues.append(f"Meta description troppo lunga ({result.description_length} car.)")

        # H1
        if result.h1_count == 0:
            result.issues.append("H1 MANCANTE")
        elif result.h1_count > 1:
            result.issues.append(f"H1 multipli ({result.h1_count})")

        # Title == H1
        if result.title and result.h1 and result.title.lower() == result.h1.lower():
            result.issues.append("Title identico a H1")

        # Canonical
        if not result.canonical:
            result.issues.append("Canonical mancante")

        # OG
        if not result.og_title:
            result.issues.append("og:title mancante")
        if not result.og_description:
            result.issues.append("og:description mancante")

    # ── Coda link ───────────────────────────────────────────────────────────

    def _enqueue_links(self, result: PageResult):
        all_links = result.links_follow + result.links_nofollow

        with self.lock:
            for link in all_links:
                if link not in self.visited:
                    if self.max_pages == 0 or (len(self.visited) + len(self.queue)) < self.max_pages:
                        self.queue.append(link)

    # ── Crawl principale ────────────────────────────────────────────────────

    def crawl(self):
        max_label = "illimitato" if self.max_pages == 0 else str(self.max_pages)

        self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")
        self.logger.info(f"{C.BOLD}  SEO CHECKER - Scansione di {self.domain}{C.RESET}")
        self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")
        self.logger.info(f"URL di partenza: {self.start_url}")
        self.logger.info(f"Max pagine: {max_label} | Workers: {self.workers} | Delay: {self.delay}s")
        self.logger.info(f"Sitemap: {'Si' if self.use_sitemap else 'No'} | Follow links: {'Si' if self.follow_links else 'No'}")
        self.logger.info(f"Rispetta robots.txt: {'Si' if self.respect_robots else 'No'}")
        self.logger.info("")

        start_time = time.time()

        # Carica URL dalla sitemap se richiesto
        if self.use_sitemap:
            sitemap_urls = self._load_sitemap()
            for url in sitemap_urls:
                self.queue.append(url)
            self.logger.info("")

        # Aggiungi la homepage se non gia' presente dalla sitemap
        if self.start_url not in self.queue:
            self.queue.appendleft(self.start_url)

        total_queued = len(self.queue)
        self.logger.info(f"URL in coda: {total_queued}")
        self.logger.info("")

        pages_scanned = 0

        with ThreadPoolExecutor(max_workers=self.workers) as executor:
            futures = {}

            while self.queue or futures:
                # Invia nuovi task dalla coda
                while self.queue and len(futures) < self.workers:
                    with self.lock:
                        if not self.queue:
                            break
                        url = self.queue.popleft()
                        if url in self.visited:
                            continue
                        self.visited.add(url)

                    future = executor.submit(self._analyze_page, url)
                    futures[future] = url
                    time.sleep(self.delay)

                if not futures:
                    break

                # Raccogli risultati completati
                done = [f for f in list(futures.keys()) if f.done()]

                if not done:
                    time.sleep(0.1)
                    continue

                for future in done:
                    url = futures.pop(future)
                    try:
                        result = future.result()
                    except Exception as e:
                        self.logger.error(f"Errore imprevisto per {url}: {e}")
                        continue

                    pages_scanned += 1
                    self.results.append(result)

                    # Accoda i nuovi link trovati (se follow_links attivo)
                    if self.follow_links and not result.error:
                        self._enqueue_links(result)

                    # Log in tempo reale
                    status_icon = f"{C.GREEN}OK{C.RESET}" if not result.has_issues else f"{C.RED}!{len(result.issues)}{C.RESET}"
                    self.logger.info(
                        f"[{pages_scanned}/{total_queued}] {status_icon} {result.url}"
                    )

                    if result.has_issues:
                        for issue in result.issues:
                            self.logger.info(f"  {C.YELLOW}-> {issue}{C.RESET}")

                    # Aggiorna totale se sono stati aggiunti link
                    with self.lock:
                        new_total = len(self.visited) + len(self.queue)
                        if new_total > total_queued:
                            total_queued = new_total

                    # Limite raggiunto
                    if self.max_pages > 0 and pages_scanned >= self.max_pages:
                        self.logger.info(f"\nLimite di {self.max_pages} pagine raggiunto.")
                        # Cancella futures rimanenti
                        for f in futures:
                            f.cancel()
                        futures.clear()
                        break

        elapsed = time.time() - start_time
        self.logger.info("")
        self.logger.info(f"{C.BOLD}Scansione completata in {elapsed:.1f}s - {pages_scanned} pagine analizzate{C.RESET}")

        self._generate_reports()

    # ── Report ──────────────────────────────────────────────────────────────

    def _generate_reports(self):
        problematic = [r for r in self.results if r.has_issues]
        clean = [r for r in self.results if not r.has_issues]

        self.logger.info("")
        self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")
        self.logger.info(f"{C.BOLD}  REPORT SOMMARIO{C.RESET}")
        self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")
        self.logger.info(f"Pagine scansionate:  {len(self.results)}")
        self.logger.info(f"{C.GREEN}Pagine OK:           {len(clean)}{C.RESET}")
        self.logger.info(f"{C.RED}Pagine con problemi: {len(problematic)}{C.RESET}")
        self.logger.info("")

        # Conteggio per tipo di problema
        issue_counts = {}
        for r in self.results:
            for issue in r.issues:
                key = re.sub(r"\(\d+ car\.\)", "", issue).strip()
                key = re.sub(r"\(\d+\)", "", key).strip()
                issue_counts[key] = issue_counts.get(key, 0) + 1

        if issue_counts:
            self.logger.info(f"{C.BOLD}Distribuzione problemi:{C.RESET}")
            for issue, count in sorted(issue_counts.items(), key=lambda x: -x[1]):
                bar = "#" * min(count, 50)
                self.logger.info(f"  {count:>5}x  {issue:<40} {C.YELLOW}{bar}{C.RESET}")
            self.logger.info("")

        # Dettaglio pagine problematiche (nel log, max 500 per non esplodere)
        if problematic:
            self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")
            self.logger.info(f"{C.BOLD}  DETTAGLIO PAGINE PROBLEMATICHE{C.RESET}")
            self.logger.info(f"{C.BOLD}{'=' * 70}{C.RESET}")

            problematic.sort(key=lambda r: -len(r.issues))

            show_max = min(len(problematic), 500)
            for i, r in enumerate(problematic[:show_max], 1):
                self.logger.info(f"\n{C.RED}[{i}] {r.url}{C.RESET}")
                self.logger.info(f"    Status: {r.status_code or 'N/A'}")
                self.logger.info(f"    Title:  {r.title or '(MANCANTE)'} [{r.title_length} car.]")
                desc_display = r.meta_description or "(MANCANTE)"
                if r.meta_description and len(r.meta_description) > 80:
                    desc_display = r.meta_description[:80] + "..."
                self.logger.info(f"    Desc:   {desc_display} [{r.description_length} car.]")
                self.logger.info(f"    H1:     {r.h1 or '(MANCANTE)'} [x{r.h1_count}]")
                for issue in r.issues:
                    self.logger.info(f"    {C.YELLOW}!! {issue}{C.RESET}")

            if len(problematic) > show_max:
                self.logger.info(f"\n  ... e altre {len(problematic) - show_max} pagine (vedi CSV/JSON per il dettaglio completo)")

        self._write_csv()
        self._write_json()

        self.logger.info("")
        self.logger.info(f"{C.BOLD}File generati:{C.RESET}")
        self.logger.info(f"  Log:  {self.log_file}")
        self.logger.info(f"  CSV:  {self.csv_file}")
        self.logger.info(f"  JSON: {self.json_file}")

    def _write_csv(self):
        with open(self.csv_file, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow([
                "URL", "Status", "Title", "Title Length",
                "Meta Description", "Description Length",
                "H1", "H1 Count", "Canonical", "Robots Meta",
                "OG Title", "OG Description",
                "Follow Links", "Nofollow Links",
                "Issues", "Has Issues"
            ])
            for r in self.results:
                writer.writerow([
                    r.url, r.status_code or "", r.title or "", r.title_length,
                    r.meta_description or "", r.description_length,
                    r.h1 or "", r.h1_count, r.canonical or "", r.robots_meta or "",
                    r.og_title or "", r.og_description or "",
                    len(r.links_follow), len(r.links_nofollow),
                    " | ".join(r.issues) if r.issues else "OK",
                    "SI" if r.has_issues else "NO",
                ])

    def _write_json(self):
        data = {
            "domain": self.domain,
            "start_url": self.start_url,
            "scan_date": datetime.now().isoformat(),
            "total_pages": len(self.results),
            "pages_with_issues": sum(1 for r in self.results if r.has_issues),
            "pages_ok": sum(1 for r in self.results if not r.has_issues),
            "issue_summary": {},
            "pages": [],
        }

        for r in self.results:
            for issue in r.issues:
                key = re.sub(r"\(\d+ car\.\)", "", issue).strip()
                key = re.sub(r"\(\d+\)", "", key).strip()
                data["issue_summary"][key] = data["issue_summary"].get(key, 0) + 1

        for r in self.results:
            data["pages"].append({
                "url": r.url,
                "status_code": r.status_code,
                "title": r.title,
                "title_length": r.title_length,
                "meta_description": r.meta_description,
                "description_length": r.description_length,
                "h1": r.h1,
                "h1_count": r.h1_count,
                "canonical": r.canonical,
                "robots_meta": r.robots_meta,
                "og_title": r.og_title,
                "og_description": r.og_description,
                "follow_links_count": len(r.links_follow),
                "nofollow_links_count": len(r.links_nofollow),
                "issues": r.issues,
                "has_issues": r.has_issues,
                "error": r.error,
            })

        with open(self.json_file, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)


# ── Entry point ─────────────────────────────────────────────────────────────

def main():
    parser = argparse.ArgumentParser(
        description="SEO Checker - Scansiona un dominio per problemi SEO",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Esempi:
  python3 seo_checker.py https://esempio.com
  python3 seo_checker.py https://esempio.com --sitemap
  python3 seo_checker.py https://esempio.com --sitemap --max-pages 0
  python3 seo_checker.py https://esempio.com --sitemap --no-follow --workers 10
        """,
    )
    parser.add_argument("url", help="URL del dominio da scansionare")
    parser.add_argument("--max-pages", type=int, default=0, help="Max pagine (0 = illimitato, default: 0)")
    parser.add_argument("--workers", type=int, default=5, help="Worker paralleli (default: 5)")
    parser.add_argument("--delay", type=float, default=0.3, help="Delay tra richieste in secondi (default: 0.3)")
    parser.add_argument("--timeout", type=int, default=15, help="Timeout per richiesta in secondi (default: 15)")
    parser.add_argument("--sitemap", action="store_true", help="Carica URL dalla sitemap.xml")
    parser.add_argument("--no-follow", action="store_true", help="Non seguire link nelle pagine (solo sitemap/URL iniziale)")
    parser.add_argument("--no-robots", action="store_true", help="Ignora robots.txt")
    parser.add_argument("--log-file", type=str, default=None, help="Nome file di log")

    args = parser.parse_args()

    crawler = SEOCrawler(
        start_url=args.url,
        max_pages=args.max_pages,
        workers=args.workers,
        delay=args.delay,
        timeout=args.timeout,
        respect_robots=not args.no_robots,
        use_sitemap=args.sitemap,
        follow_links=not args.no_follow,
        log_file=args.log_file,
    )

    try:
        crawler.crawl()
    except KeyboardInterrupt:
        print(f"\n{C.YELLOW}Scansione interrotta. Genero report parziale...{C.RESET}")
        crawler._generate_reports()
        sys.exit(1)


if __name__ == "__main__":
    main()
