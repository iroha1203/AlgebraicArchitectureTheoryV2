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

  // Check whether a URL exists in a collection (prevents 404 hreflang / language toggle links).
  eleventyConfig.addFilter("hasUrl", (items, targetUrl) => {
    if (!items || !targetUrl) return false;
    return items.some((p) => p.url === targetUrl);
  });

  // Format Date or YYYY-MM-DD string as ISO date (YYYY-MM-DD).
  eleventyConfig.addFilter("isoDate", (value) => {
    if (!value) return "";
    if (typeof value === "string") {
      const m = value.match(/^(\d{4}-\d{2}-\d{2})/);
      if (m) return m[1];
    }
    const d = value instanceof Date ? value : new Date(value);
    if (Number.isNaN(d.getTime())) return "";
    return d.toISOString().slice(0, 10);
  });

  // Format Date or YYYY-MM-DD string as RFC 3339 timestamp for Atom / JSON-LD.
  eleventyConfig.addFilter("rfc3339Date", (value) => {
    const iso = typeof value === "string" && /^\d{4}-\d{2}-\d{2}$/.test(value)
      ? `${value}T00:00:00Z`
      : null;
    if (iso) return iso;
    const d = value instanceof Date ? value : new Date(value);
    if (Number.isNaN(d.getTime())) return "";
    return d.toISOString().replace(/\.\d{3}Z$/, "Z");
  });

  // Safe JSON string literal for JSON-LD templates.
  eleventyConfig.addFilter("json", (value) => JSON.stringify(value ?? ""));

  // Safe XML text escaping for Atom feeds.
  eleventyConfig.addFilter("xmlEscape", (value) =>
    String(value ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&apos;")
  );

  // Filter blog posts linked to a given paper slug.
  eleventyConfig.addFilter("byRelatedPaper", (posts, paperSlug) => {
    if (!posts || !paperSlug) return [];
    return posts.filter(
      (p) => Array.isArray(p.data.relatedPapers) && p.data.relatedPapers.includes(paperSlug)
    );
  });

  // Resolve paper objects from an array of paper slugs.
  eleventyConfig.addFilter("papersBySlugs", (papers, slugs) => {
    if (!papers || !Array.isArray(slugs) || slugs.length === 0) return [];
    return slugs
      .map((s) => papers.find((p) => p.data.paperSlug === s))
      .filter(Boolean);
  });

  // Compute prev/next navigation within a blog series (ordered by seriesOrder ascending).
  eleventyConfig.addFilter("seriesPrevNext", (posts, seriesId, currentUrl) => {
    if (!posts || !seriesId) return { prev: null, next: null, items: [] };
    const items = posts
      .filter((p) => p.data.series === seriesId)
      .sort((a, b) => (a.data.seriesOrder ?? 999) - (b.data.seriesOrder ?? 999));
    const idx = items.findIndex((p) => p.url === currentUrl);
    if (idx === -1) return { prev: null, next: null, items };
    return {
      prev: idx > 0 ? items[idx - 1] : null,
      next: idx < items.length - 1 ? items[idx + 1] : null,
      items,
    };
  });

  // Estimate reading time in minutes (EN: ~220 wpm, JA: ~500 chars/min).
  eleventyConfig.addFilter("readingTime", (content, isJa) => {
    const plain = String(content || "").replace(/<[^>]+>/g, " ").replace(/\s+/g, " ").trim();
    if (!plain) return 1;
    if (isJa) {
      const chars = plain.replace(/\s/g, "").length;
      return Math.max(1, Math.round(chars / 550));
    }
    const words = plain.split(" ").filter(Boolean).length;
    return Math.max(1, Math.round(words / 220));
  });

  // Return adjacent (newer/older) posts in a chronological collection.
  eleventyConfig.addFilter("adjacentPosts", (posts, currentUrl) => {
    if (!posts || !currentUrl) return { prev: null, next: null };
    const idx = posts.findIndex((p) => p.url === currentUrl);
    if (idx === -1) return { prev: null, next: null };
    return {
      next: idx > 0 ? posts[idx - 1] : null,
      prev: idx < posts.length - 1 ? posts[idx + 1] : null,
    };
  });

  // Sort helper for dated content (newest first, then seriesOrder descending).
  const sortByDateDesc = (a, b) => {
    const da = String(a.data.dateStr || (a.date instanceof Date ? a.date.toISOString().slice(0, 10) : a.data.date || ""));
    const db = String(b.data.dateStr || (b.date instanceof Date ? b.date.toISOString().slice(0, 10) : b.data.date || ""));
    if (db !== da) return db.localeCompare(da);
    return (b.data.seriesOrder ?? 0) - (a.data.seriesOrder ?? 0);
  };

  // Blog collections (EN / JA).
  eleventyConfig.addCollection("blogEn", (api) =>
    api
      .getFilteredByGlob("src/outreach/blog/*/index.md")
      .filter((p) => !p.data.eleventyExcludeFromCollections)
      .sort(sortByDateDesc)
  );
  eleventyConfig.addCollection("blogJa", (api) =>
    api
      .getFilteredByGlob("src/ja/outreach/blog/*/index.md")
      .filter((p) => !p.data.eleventyExcludeFromCollections)
      .sort(sortByDateDesc)
  );

  // Paper collections (EN / JA).
  eleventyConfig.addCollection("papersEn", (api) =>
    api
      .getFilteredByGlob("src/outreach/papers/*/index.md")
      .filter((p) => !p.data.eleventyExcludeFromCollections)
      .sort(sortByDateDesc)
  );
  eleventyConfig.addCollection("papersJa", (api) =>
    api
      .getFilteredByGlob("src/ja/outreach/papers/*/index.md")
      .filter((p) => !p.data.eleventyExcludeFromCollections)
      .sort(sortByDateDesc)
  );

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
