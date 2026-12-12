module.exports = function (eleventyConfig) {
  eleventyConfig.addPassthroughCopy("src/assets");
  eleventyConfig.addPassthroughCopy("src/robots.txt");
  eleventyConfig.addPassthroughCopy("src/CNAME");
  eleventyConfig.addPassthroughCopy("src/.nojekyll");
  eleventyConfig.addPassthroughCopy("src/_redirects");
  eleventyConfig.addPassthroughCopy("src/favicon.ico");

  // Configure Markdown: allow raw HTML, preserve math blocks for KaTeX auto-render,
  // and add heading IDs automatically so the right-rail TOC works on every monograph/doc page.
  eleventyConfig.amendLibrary("md", (mdLib) => {
    const defaultFence =
      mdLib.renderer.rules.fence ||
      function (tokens, idx, options, env, self) {
        return self.renderToken(tokens, idx, options);
      };

    mdLib.renderer.rules.fence = (tokens, idx, options, env, self) => {
      const token = tokens[idx];
      const info = (token.info || "").trim();
      if (info === "math") {
        return `<div class="math-display">$$\n${mdLib.utils.escapeHtml(token.content.trim())}\n$$</div>\n`;
      }
      return defaultFence(tokens, idx, options, env, self);
    };

    // Protect $$...$$ display math blocks from markdown-it parsing.
    mdLib.block.ruler.before(
      "fence",
      "math_block",
      (state, startLine, endLine, silent) => {
        if (state.sCount[startLine] - state.blkIndent >= 4) return false;
        let pos = state.bMarks[startLine] + state.tShift[startLine];
        let max = state.eMarks[startLine];
        if (pos + 2 > max) return false;
        if (state.src.charCodeAt(pos) !== 0x24 || state.src.charCodeAt(pos + 1) !== 0x24) {
          return false;
        }

        pos += 2;
        const firstLineRest = state.src.slice(pos, max);
        const trimmedFirst = firstLineRest.trim();

        // Single-line $$...$$ block.
        if (trimmedFirst.endsWith("$$") && trimmedFirst.length > 2) {
          if (silent) return true;
          const token = state.push("math_block", "div", 0);
          token.block = true;
          token.markup = "$$";
          token.content = trimmedFirst.slice(0, -2).trim();
          token.map = [startLine, startLine + 1];
          state.line = startLine + 1;
          return true;
        }

        // Multi-line $$ ... $$ block.
        let nextLine = startLine;
        let found = false;
        let lastLineContent = "";
        while (++nextLine < endLine) {
          const linePos = state.bMarks[nextLine] + state.tShift[nextLine];
          const lineMax = state.eMarks[nextLine];
          if (linePos < lineMax && state.sCount[nextLine] < state.blkIndent) break;
          const lineText = state.src.slice(linePos, lineMax).trimEnd();
          if (lineText.endsWith("$$")) {
            lastLineContent = lineText.slice(0, -2);
            found = true;
            break;
          }
        }
        if (!found) return false;
        if (silent) return true;

        const body = state.getLines(startLine + 1, nextLine, state.tShift[startLine], true);
        const parts = [];
        if (firstLineRest.trim()) parts.push(firstLineRest.trim());
        if (body) parts.push(body.replace(/\n$/, ""));
        if (lastLineContent.trim()) parts.push(lastLineContent.trim());

        const token = state.push("math_block", "div", 0);
        token.block = true;
        token.markup = "$$";
        token.content = parts.join("\n").trim();
        token.map = [startLine, nextLine + 1];
        state.line = nextLine + 1;
        return true;
      },
      { alt: ["paragraph", "reference", "blockquote", "list"] }
    );

    mdLib.renderer.rules.math_block = (tokens, idx) =>
      `<div class="math-display">$$\n${mdLib.utils.escapeHtml(tokens[idx].content)}\n$$</div>\n`;

    // Protect inline $$...$$ display math from markdown-it escape/emphasis/link rules.
    mdLib.inline.ruler.before("escape", "math_display_inline", (state, silent) => {
      const src = state.src;
      const start = state.pos;
      const max = state.posMax;
      if (start + 4 > max) return false;
      if (src.charCodeAt(start) !== 0x24 || src.charCodeAt(start + 1) !== 0x24) {
        return false;
      }

      let pos = start + 2;
      let found = false;
      while (pos + 1 < max) {
        const ch = src.charCodeAt(pos);
        if (ch === 0x5c /* \ */) {
          pos += 2;
          continue;
        }
        if (ch === 0x0a && src.charCodeAt(pos + 1) === 0x0a) {
          return false;
        }
        if (ch === 0x24 && src.charCodeAt(pos + 1) === 0x24) {
          found = true;
          break;
        }
        pos++;
      }
      if (!found) return false;

      const content = src.slice(start + 2, pos);
      if (!content.trim()) return false;

      if (!silent) {
        const token = state.push("math_display_inline", "math", 0);
        token.markup = "$$";
        token.content = content;
      }
      state.pos = pos + 2;
      return true;
    });

    mdLib.renderer.rules.math_display_inline = (tokens, idx) =>
      `$$${mdLib.utils.escapeHtml(tokens[idx].content)}$$`;

    // Protect inline $...$ math from markdown-it escape/emphasis/link rules.
    mdLib.inline.ruler.before("escape", "math_inline", (state, silent) => {
      const src = state.src;
      const start = state.pos;
      const max = state.posMax;
      if (start + 2 > max) return false;
      if (src.charCodeAt(start) !== 0x24) return false;
      if (start + 1 < max && src.charCodeAt(start + 1) === 0x24) return false;

      let pos = start + 1;
      let found = false;
      while (pos < max) {
        const ch = src.charCodeAt(pos);
        if (ch === 0x5c /* \ */) {
          pos += 2;
          continue;
        }
        if (ch === 0x0a && pos + 1 < max && src.charCodeAt(pos + 1) === 0x0a) {
          return false;
        }
        if (ch === 0x24) {
          found = true;
          break;
        }
        pos++;
      }
      if (!found) return false;

      const content = src.slice(start + 1, pos);
      if (!content.trim()) return false;

      if (!silent) {
        const token = state.push("math_inline", "math", 0);
        token.markup = "$";
        token.content = content;
      }
      state.pos = pos + 1;
      return true;
    });

    mdLib.renderer.rules.math_inline = (tokens, idx) =>
      `$${mdLib.utils.escapeHtml(tokens[idx].content)}$`;

    const slugify = (str) =>
      str
        .toLowerCase()
        .replace(/[^\p{L}\p{N}\s-]/gu, "")
        .trim()
        .replace(/\s+/g, "-");

    const defaultHeadingOpen =
      mdLib.renderer.rules.heading_open ||
      function (tokens, idx, options, env, self) {
        return self.renderToken(tokens, idx, options);
      };

    mdLib.renderer.rules.heading_open = (tokens, idx, options, env, self) => {
      const token = tokens[idx];
      if ((token.tag === "h2" || token.tag === "h3") && !token.attrGet("id")) {
        const next = tokens[idx + 1];
        if (next && next.content) {
          const id = slugify(next.content);
          if (id) token.attrSet("id", id);
        }
      }
      return defaultHeadingOpen(tokens, idx, options, env, self);
    };
  });

  // Relative prefix from a page URL back to the site root ("", "../", "../../", ...).
  eleventyConfig.addFilter("relprefix", (url) => {
    if (!url || url === "/") return "";
    const depth = url.split("/").filter(Boolean).length;
    return "../".repeat(depth);
  });

  // Detect Japanese route (/ja/ or /ja/...).
  eleventyConfig.addFilter("isJa", (url) => {
    if (!url) return false;
    return url === "/ja/" || url.startsWith("/ja/");
  });

  // Compute the exact counterpart URL in the other language (EN <-> JA).
  eleventyConfig.addFilter("altLangUrl", (url) => {
    if (!url || url === "/") return "/ja/";
    if (url === "/ja/") return "/";
    if (url.startsWith("/ja/")) return url.slice(3);
    return `/ja${url}`;
  });

  // Build relative link from current page URL to a target root-relative path ("/aat/..." -> "../aat/...").
  eleventyConfig.addFilter("relTo", (targetUrl, currentUrl) => {
    const depth = !currentUrl || currentUrl === "/" ? 0 : currentUrl.split("/").filter(Boolean).length;
    const prefix = depth === 0 ? "" : "../".repeat(depth);
    const cleanTarget = targetUrl === "/" ? "" : targetUrl.replace(/^\//, "");
    return prefix + cleanTarget || "./";
  });

  // Flatten grouped nav items and return { prev, next } around currentUrl.
  eleventyConfig.addFilter("prevNext", (groups, currentUrl, lang) => {
    const flat = [];
    const base = lang === "ja" ? "/ja" : "";
    for (const g of groups || []) {
      for (const item of g.items || []) {
        flat.push({
          url: `${base}${item.path}`,
          title: lang === "ja" ? item.ja : item.en,
        });
      }
    }
    const idx = flat.findIndex((i) => i.url === currentUrl);
    if (idx === -1) return { prev: null, next: null };
    return {
      prev: idx > 0 ? flat[idx - 1] : null,
      next: idx < flat.length - 1 ? flat[idx + 1] : null,
    };
  });

  // All public pages (.html and .md) sorted by front matter `order`.
  eleventyConfig.addCollection("pages", (api) =>
    api
      .getFilteredByGlob(["src/**/index.html", "src/**/index.md"])
      .filter((p) => !p.data.eleventyExcludeFromCollections)
      .sort((a, b) => (a.data.order ?? 999) - (b.data.order ?? 999))
  );

  return {
    dir: {
      input: "src",
      output: "_site",
      layouts: "_layouts",
      includes: "_includes",
      data: "_data",
    },
    htmlTemplateEngine: "njk",
    markdownTemplateEngine: "njk",
  };
};
