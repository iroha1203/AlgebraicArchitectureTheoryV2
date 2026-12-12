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
        return `<div class="math-display">$$\n${token.content.trim()}\n$$</div>\n`;
      }
      return defaultFence(tokens, idx, options, env, self);
    };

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
