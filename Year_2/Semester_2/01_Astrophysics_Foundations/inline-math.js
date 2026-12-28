/tmp/astro-math.js:31
})();
 ^

SyntaxError: Unexpected token ')'
    at wrapSafe (node:internal/modules/cjs/loader:1873:18)
    at checkSyntax (node:internal/main/check_syntax:88:3)

Node.js v24.24.0
// Literate module comments are Markdown. Convert the inline dollar pairs
// in prose only. Leave the Lean listings, links and literal code intact.
(() => {
  for (const a of document.querySelectorAll('a[href]')) {
  if (!window.katex) return;
  for (const block of document.querySelectorAll('.md-text.mod-doc')) {
    const walker = document.createTreeWalker(block, NodeFilter.SHOW_TEXT);
    const runs = [];
    while (walker.nextNode()) {
      const text = walker.currentNode;
      if (text.data.includes('$') && !text.parentElement.closest('pre,code,.math,.katex,a')) {
        runs.push(text);
      }
    }
    for (const text of runs) {
      const fragment = document.createDocumentFragment();
      let offset = 0;
      for (const m of text.data.matchAll(/\$([^$]+)\$/g)) {
        fragment.append(text.data.slice(offset, m.index));
        const span = document.createElement('span');
        window.katex.render(m[1], span, { throwOnError: false, strict: 'ignore', trust: false });
        fragment.append(span);
        offset = m.index + m[0].length;
      }
      if (offset) {
        fragment.append(text.data.slice(offset));
        text.replaceWith(fragment);
      }
    }
  }
})();

