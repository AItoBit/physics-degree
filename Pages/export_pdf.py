"""Render the published Verso book pages as searchable print editions."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import PurePosixPath
from threading import Thread

from playwright.sync_api import sync_playwright


PRINT_STYLE = """
@page { size: A4; margin: 18mm 17mm 20mm; }
html, body { height: auto !important; overflow: visible !important; }
main { min-height: 0 !important; }
body { color: #172533; background: white; }
.sidebar, .title-bar, .search-wrapper, .copy-button, .tippy-box,
button, [role="dialog"], .skip-link { display: none !important; }
.main-area, .content-wrapper {
  display: block !important; position: static !important; height: auto !important;
  width: 100% !important; max-width: none !important; margin: 0 !important;
  padding: 0 !important; overflow: visible !important;
}
h1, h2, h3, h4 { break-after: avoid; }
p, li { widows: 3; orphans: 3; }
figure, .katex-display { break-inside: avoid; }
img, svg { max-width: 100%; }
pre, .hl.lean.block { white-space: pre-wrap !important; overflow-wrap: anywhere; }
a { text-decoration: none; }
"""


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format, *args):
        pass


def export_books(site, editions, executable=None):
    handler = partial(QuietHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        worker = Thread(target=server.serve_forever, daemon=True)
        worker.start()
        origin = f"http://127.0.0.1:{server.server_port}/"
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(executable_path=executable)
                page = browser.new_page()
                for source, destination, title in editions:
                    response = page.goto(origin + source, wait_until="load")
                    if not response or not response.ok:
                        raise RuntimeError(f"Cannot read Verso book {source}")
                    main = page.locator("main")
                    if len(main.inner_text().strip()) < 1000:
                        raise ValueError(f"Missing manuscript text in {source}")
                    main.locator("details").evaluate_all(
                        "(elements) => elements.forEach(element => element.open = true)"
                    )
                    page.add_style_tag(content=PRINT_STYLE)
                    page.evaluate(
                        "title => {"
                        "  document.title = title;"
                        "  document.querySelectorAll('main a[href]').forEach(anchor => {"
                        "    if (anchor.origin === location.origin && anchor.pathname !== location.pathname)"
                        "      anchor.href = 'https://aitobit.github.io/physics-degree' + anchor.pathname + anchor.hash;"
                        "  });"
                        "}", title
                    )
                    page.evaluate("document.fonts.ready")
                    target = site / PurePosixPath(destination)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    page.pdf(
                        path=target, prefer_css_page_size=True, print_background=True,
                        tagged=True, outline=True, display_header_footer=True,
                        header_template="<span></span>",
                        footer_template='<div style="font:9px sans-serif;text-align:center;width:100%">'
                                        '<span class="pageNumber"></span> / <span class="totalPages"></span></div>',
                    )
                    if target.stat().st_size < 10000:
                        raise ValueError(f"PDF output is unexpectedly small: {destination}")
                    print(f"Exported {destination}")
                browser.close()
        finally:
            server.shutdown()
            worker.join()
