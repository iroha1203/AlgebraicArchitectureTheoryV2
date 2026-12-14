# SHIGURE — English LaTeX source

This directory contains the English LaTeX source for the SHIGURE paper, aligned
with the formatting and build conventions of the Rising Sea paper
(`../../rising-sea/en/`). The Japanese manuscript lives in `../ja/`.

## Structure

| File | Contents |
| --- | --- |
| `main.tex` | Preamble, title, abstract, parts, chapters, bibliography, appendices |
| `00-abstract.tex` | Abstract and keywords (included in `abstract` environment) |
| `00-introduction.tex` | Unnumbered Introduction |
| `00-notation.tex` | Preliminaries and Notation (sections P.1--P.4) |
| `01-foundations.tex` .. `10-deformation.tex` | Chapters 1--10 across Parts I--III |
| `11-related-work.tex` | Related Work (sections R.1--R.5) |
| `12-conclusions-and-further-directions.tex` | Conclusions and Further Directions |
| `appendix-a-*.tex` .. `appendix-d-*.tex` | Appendices A--D |
| `references.bib` | Bibliography matching `../ja/13-references.md` |
| `figures/*.tex` | TikZ figures redrawn from `../figures/*.svg` in English |
| `arxiv-abstract.txt` | Plain-ASCII abstract within arXiv's 1,920-character limit |

## Build and check

Run from the repository root:

```bash
python3 outreach/paper/_tools/paper.py check outreach/paper/shigure/paper.json
python3 outreach/paper/_tools/paper.py build outreach/paper/shigure/paper.json --out .tmp/paper-shigure
python3 outreach/paper/_tools/paper.py check outreach/paper/shigure/paper.json --pdf .tmp/paper-shigure/build/main.pdf
```

## Links for arXiv and Zenodo distribution

- Every `\href` in `en/*.tex` uses an explicit `https://` URL (arXiv, Zenodo,
  DOI, or pinned GitHub release/commit). No relative file links (`../...`) are
  embedded in the LaTeX source, so the PDF built on arXiv has zero broken links.
- Reproduction assets (CSV files, ArchSig inputs, Geth harnesses, Python
  scripts, and auxiliary Lean files) are packaged in the companion Zenodo
  deposit and referenced by their archive-relative paths in `\texttt{...}`
  (documented in Preliminaries Section P.4 and Appendix B). Once the Zenodo
  record DOI is minted, add the DOI link in `00-notation.tex` (Section P.4),
  `appendix-a-lean-correspondence.tex` (Section A.3), and
  `appendix-b-reproduction.tex` (opening paragraph) before uploading the final
  source bundle to arXiv.

## Conventions (aligned with Rising Sea)

- **Class and layout:** `\documentclass[11pt]{report}`, `lmodern`, `T1`,
  `margin=1.1in`, `\linespread{1.15}`, `\emergencystretch=1.5em`, `linkblue`
  hyperlinks, `booktabs` + `xltabular` tables.
- **Numbering:** One shared theorem counter per chapter (`definition`,
  `setting`, `lemma`, `proposition`, `theorem`, `corollary`, `construction`,
  `example`, `remark`), matching the Japanese manuscript numbering exactly.
- **Labels:**
  - Chapters: `chap:1` .. `chap:10`; Appendices: `app:A` .. `app:D`
  - Sections: `sec:1.1`, `sec:P.1`, `sec:R.1`, `sec:A.1`, etc.
  - Numbered items: `def:1.1`, `set:4.1`, `lem:4.2`, `prop:1.4`, `thm:4.4`, `cor:4.8`
  - Figures: `fig:0.1`, `fig:1.1`, etc.
- **ASCII only:** All `.tex` and `.bib` files use pure ASCII (LaTeX accent
  commands for non-ASCII author names, `--`/`---` for dashes, `` `` '' `` for
  quotes, `\S` for section signs).
- **Citations:** `\cite{Key}` or `\cite[Section/Theorem]{Key}`; bibliography
  labels print `[Key]` in the order of `../ja/13-references.md`.

## Terminology correspondence

| Japanese | English |
| --- | --- |
| 代数的アーキテクチャ論 (AAT) | Algebraic Architecture Theory (AAT) |
| SHIGURE エンジン | SHIGURE engine |
| 署名・構造・担体 | signature, structure, carrier |
| 原始表示 | primitive presentation |
| 宣言文脈・変数文脈 | declaration context, variable context |
| 実現・実現方式 | realization, realization scheme (or mode) |
| 観測・観測ファイバー | observation, observation fiber |
| 要求充足集合 | requirement-satisfying set |
| 許容編集・許容操作 | permitted edit, permitted operation |
| 変更範囲・許可範囲 | change scope, permitted scope |
| 包含極小 | inclusion-minimal |
| アリアドネ | Ariadne |
| 共通処理・生成側・再実行側 ($C,G,V$) | shared function, generation path, replay path |
| 入口残高・最終残高 | entry balance, final balance |
| 出金・出金一覧・受取人 | withdrawal, withdrawal list, recipient |
| 上流テスト | upstream tests |
| 故障注入（フォールトインジェクション） | fault injection |
| 障害（obstruction） | obstruction |
| 貼り合わせ | gluing |
| 双対数環 | ring of dual numbers |
| 3連打 | three consecutive beats (triple-hit) |
| 五枚の札 | five cards |
| 二本の棒 | two rods |
| 仮面のメリーゴーラウンド | masked carousel |
| 双子の舞台 | twin stage / twins |
