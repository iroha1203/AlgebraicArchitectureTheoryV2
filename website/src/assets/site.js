// site.js — Minimal progressive enhancement (tabs, copy buttons, auto TOC, mobile nav).

document.addEventListener("DOMContentLoaded", () => {
  const chapters = document.querySelector("[data-chapters]");
  if (chapters) {
    const narrow = window.matchMedia("(max-width: 900px)");
    const setChapterLayout = () => { chapters.open = !narrow.matches; };
    setChapterLayout();
    narrow.addEventListener("change", setChapterLayout);
  }

  // 1. Mobile navigation drawer
  const menuBtn = document.querySelector("[data-menu-toggle]");
  const navLinks = document.querySelector("[data-nav-links]");
  if (menuBtn && navLinks) {
    menuBtn.addEventListener("click", () => {
      const open = navLinks.classList.toggle("is-open");
      menuBtn.setAttribute("aria-expanded", String(open));
    });
  }

  // 2. Interactive specimen tabs (ArchSig) & Outreach Blog/Papers tabs
  document.querySelectorAll(".arch-tabs").forEach((group) => {
    const buttons = group.querySelectorAll(".arch-tab-btn");
    const panels = group.querySelectorAll(".arch-tab-panel");
    buttons.forEach((btn) => {
      btn.addEventListener("click", () => {
        const key = btn.dataset.tab;
        buttons.forEach((b) => b.setAttribute("aria-selected", String(b === btn)));
        panels.forEach((p) => {
          p.hidden = p.dataset.panel !== key;
        });
      });
    });
  });

  const outreachTabs = document.querySelector("[data-outreach-tabs]");
  if (outreachTabs) {
    const buttons = Array.from(outreachTabs.querySelectorAll("[data-outreach-tab]"));
    const panels = document.querySelectorAll("[data-outreach-panel]");
    const activate = (key, updateHash) => {
      buttons.forEach((b) => {
        const active = b.dataset.outreachTab === key;
        b.setAttribute("aria-selected", String(active));
        b.setAttribute("tabindex", active ? "0" : "-1");
      });
      panels.forEach((p) => {
        p.hidden = p.dataset.outreachPanel !== key;
      });
      document.body.dataset.outreachMode = key;
      if (updateHash && history.replaceState) {
        history.replaceState(null, "", `#${key}`);
      }
    };
    buttons.forEach((btn, idx) => {
      btn.addEventListener("click", () => activate(btn.dataset.outreachTab, true));
      btn.addEventListener("keydown", (e) => {
        let nextIdx = null;
        if (e.key === "ArrowRight") nextIdx = (idx + 1) % buttons.length;
        else if (e.key === "ArrowLeft") nextIdx = (idx - 1 + buttons.length) % buttons.length;
        else if (e.key === "Home") nextIdx = 0;
        else if (e.key === "End") nextIdx = buttons.length - 1;
        if (nextIdx !== null) {
          e.preventDefault();
          buttons[nextIdx].focus();
          activate(buttons[nextIdx].dataset.outreachTab, true);
        }
      });
    });
    const initial = window.location.hash === "#papers" ? "papers" : "blog";
    activate(initial, false);
    window.addEventListener("hashchange", () => {
      if (window.location.hash === "#papers") activate("papers", false);
      else if (window.location.hash === "#blog") activate("blog", false);
    });
  }

  const blogProse = document.querySelector(".blog-prose");

  // Heading anchor copy links (#) inside .blog-prose
  if (blogProse) {
    const isJa = document.documentElement.lang === "ja";
    blogProse.querySelectorAll("h2[id], h3[id]").forEach((h) => {
      const a = document.createElement("a");
      a.className = "heading-anchor";
      a.href = `#${h.id}`;
      a.setAttribute("aria-label", isJa ? "この見出しへのリンクをコピー" : "Copy link to section");
      a.textContent = "#";
      a.addEventListener("click", (e) => {
        e.preventDefault();
        const url = `${window.location.origin}${window.location.pathname}#${h.id}`;
        navigator.clipboard?.writeText(url);
        if (history.replaceState) history.replaceState(null, "", `#${h.id}`);
        a.classList.add("is-copied");
        setTimeout(() => a.classList.remove("is-copied"), 1200);
      });
      h.appendChild(a);
    });

    // Click-to-zoom lightbox for diagrams and figures inside .blog-prose
    const imgs = blogProse.querySelectorAll("img");
    if (imgs.length > 0) {
      const overlay = document.createElement("div");
      overlay.className = "blog-lightbox";
      overlay.setAttribute("role", "dialog");
      overlay.setAttribute("aria-modal", "true");
      overlay.hidden = true;
      overlay.innerHTML = '<button type="button" class="blog-lightbox-close" aria-label="Close">×</button><img alt=""><p class="blog-lightbox-cap"></p>';
      document.body.appendChild(overlay);
      const lbImg = overlay.querySelector("img");
      const lbCap = overlay.querySelector(".blog-lightbox-cap");
      const closeLb = () => { overlay.hidden = true; document.body.style.overflow = ""; };
      overlay.addEventListener("click", (e) => { if (e.target === overlay || e.target.classList.contains("blog-lightbox-close")) closeLb(); });
      document.addEventListener("keydown", (e) => { if (e.key === "Escape" && !overlay.hidden) closeLb(); });
      imgs.forEach((img) => {
        img.classList.add("is-zoomable");
        img.addEventListener("click", () => {
          lbImg.src = img.currentSrc || img.src;
          lbImg.alt = img.alt || "";
          lbCap.textContent = img.alt || "";
          overlay.hidden = false;
          document.body.style.overflow = "hidden";
        });
      });
    }
  }

  // Reading progress bar on blog posts
  const progressBar = document.querySelector("[data-reading-progress]");
  if (progressBar && blogProse) {
    const updateProgress = () => {
      const rect = blogProse.getBoundingClientRect();
      const total = Math.max(1, blogProse.offsetHeight - window.innerHeight * 0.6);
      const passed = Math.min(total, Math.max(0, -rect.top + window.innerHeight * 0.15));
      progressBar.style.transform = `scaleX(${(passed / total).toFixed(4)})`;
    };
    window.addEventListener("scroll", updateProgress, { passive: true });
    updateProgress();
  }

  // Enhance code blocks inside .blog-prose with language label + Copy button
  if (blogProse) {
    const isJa = document.documentElement.lang === "ja";
    blogProse.querySelectorAll("pre").forEach((pre) => {
      if (pre.closest(".code-block-wrap")) return;
      const code = pre.querySelector("code");
      const langClass = code ? Array.from(code.classList).find((c) => c.startsWith("language-")) : null;
      const lang = langClass ? langClass.replace("language-", "") : "";
      const wrap = document.createElement("div");
      wrap.className = "blog-code-wrap";
      const bar = document.createElement("div");
      bar.className = "blog-code-bar";
      bar.innerHTML = `<span class="blog-code-lang">${lang || "code"}</span>`;
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "blog-code-copy";
      btn.textContent = isJa ? "コピー" : "Copy";
      btn.addEventListener("click", () => {
        navigator.clipboard?.writeText(pre.innerText.trimEnd());
        const prev = btn.textContent;
        btn.textContent = isJa ? "コピーしました" : "Copied";
        btn.classList.add("is-copied");
        setTimeout(() => {
          btn.textContent = prev;
          btn.classList.remove("is-copied");
        }, 1400);
      });
      bar.appendChild(btn);
      pre.parentNode.insertBefore(wrap, pre);
      wrap.appendChild(bar);
      wrap.appendChild(pre);
    });
  }

  // 3. Copy-to-clipboard buttons (supports data-copy-text or copying sibling/container <pre>)
  document.querySelectorAll("[data-copy-text], [data-copy-code]").forEach((btn) => {
    btn.addEventListener("click", () => {
      let text = btn.getAttribute("data-copy-text");
      if (text === null) {
        const wrap = btn.closest(".code-block-wrap, .primitive-card, .install-box");
        const pre = wrap ? wrap.querySelector("pre") : null;
        text = pre ? pre.innerText : "";
      }
      if (!text) return;
      navigator.clipboard?.writeText(text.trimEnd());
      const prev = btn.textContent;
      const doneLabel = btn.getAttribute("data-copied-label") || "Copied";
      btn.textContent = doneLabel;
      btn.classList.add("is-copied");
      setTimeout(() => {
        btn.textContent = prev;
        btn.classList.remove("is-copied");
      }, 1500);
    });
  });

  // 4. Auto-populate right-rail TOC from h2[id] + scroll-spy active state (before appending # anchors)
  const tocList = document.querySelector("[data-auto-toc]");
  const article = document.querySelector(".mono-article, .blog-prose");
  if (tocList && article) {
    const headings = Array.from(article.querySelectorAll("h2[id]"));
    if (headings.length === 0) {
      const card = tocList.closest(".rail-card, .blog-toc-card");
      if (card) card.hidden = true;
    } else {
      const tocLinks = new Map();
      headings.forEach((h) => {
        const li = document.createElement("li");
        const a = document.createElement("a");
        a.href = `#${h.id}`;
        a.textContent = h.textContent.replace(/#$/, "").trim();
        li.appendChild(a);
        tocList.appendChild(li);
        tocLinks.set(h.id, a);
      });
      if ("IntersectionObserver" in window) {
        let currentId = headings[0].id;
        const setActive = (id) => {
          currentId = id;
          tocLinks.forEach((a, key) => a.classList.toggle("is-active", key === id));
        };
        setActive(currentId);
        const obs = new IntersectionObserver(
          (entries) => {
            const visible = entries.filter((e) => e.isIntersecting);
            if (visible.length > 0) {
              setActive(visible[0].target.id);
            }
          },
          { rootMargin: "-10% 0px -72% 0px", threshold: 0 }
        );
        headings.forEach((h) => obs.observe(h));
      }
    }
  }

  // 5. Outreach blog "Show more" toggle
  const blogMoreBtn = document.querySelector("[data-blog-more-btn]");
  if (blogMoreBtn) {
    blogMoreBtn.addEventListener("click", () => {
      const extras = document.querySelectorAll("[data-blog-extra]");
      extras.forEach((el) => {
        el.hidden = false;
      });
      blogMoreBtn.setAttribute("aria-expanded", "true");
      const wrap = blogMoreBtn.closest("[data-blog-more-wrap]");
      if (wrap) wrap.hidden = true;
      const firstLink = extras[0]?.querySelector("a");
      if (firstLink) firstLink.focus();
    });
  }
});
