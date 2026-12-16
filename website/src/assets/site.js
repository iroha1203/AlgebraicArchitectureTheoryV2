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

  // 2. Interactive specimen tabs (ArchSig)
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

  // 4. Auto-populate right-rail TOC from h2[id] in monograph / research pages
  const tocList = document.querySelector("[data-auto-toc]");
  const article = document.querySelector(".mono-article");
  if (tocList && article) {
    const headings = article.querySelectorAll("h2[id]");
    if (headings.length === 0) {
      const card = tocList.closest(".rail-card");
      if (card) card.hidden = true;
    } else {
      headings.forEach((h) => {
        const li = document.createElement("li");
        const a = document.createElement("a");
        a.href = `#${h.id}`;
        a.textContent = h.textContent;
        li.appendChild(a);
        tocList.appendChild(li);
      });
    }
  }
});
