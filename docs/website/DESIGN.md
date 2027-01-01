# Website Design — 2-Site Coexisting Architecture ("Two Worlds, One Author")

この文書は、フルリニューアル版 `iroha1203.dev`（トラッキング Issue: `#7100`）の設計方針、ビジュアル言語、レイアウト契約、および Site A / Site B 並列実装のためのインターフェースを定める。

## 1. コンセプト：2つの世界、1人の作者

1つのドメイン `https://iroha1203.dev/` の下に、完全に独立した2つのサイトが同居する。

1. **ホーム（ポータル：`portal.njk`）**
   - 共通ナビを廃し、極小ポータルバー＋左右 50/50 の入口（左：SHIGURE Research / 右：ArchSig v0.6.1）を配置。
   - 下段に Outreach（Featured 記事＋アーカイブ導線）と著者プロフィール（Hiroyuki Nakahata `@iroha1203`）を置く。
   - `/outreach/`・`/ja/outreach/` もホーム配下として管理する。
2. **サイトA：SHIGURE Research（`research.njk` — 和紙の世界）**
   - 世界観：**生成り和紙（`#f6f3ec`）× 松煙墨（`#1a1c1e`）× 藍鉄（`#1d3557`）× 朱（`#b83b2a`）**。
   - 専用ヘッダー：`Vision` / `Monograph` / `Lean Status` の3項目＋右端に `EN/日本語` と黒鉄色の `ArchSig Tool ↗` 切替チップ。
   - 3カラムモノグラフ（`monographLayout: true`）：左に全7部24章＋付録A–Eのナビ（`_data/aatNav.json`）、中央に Serif 本文＋KaTeX 数式、右に自動TOC＋Lean アンカー。
3. **サイトB：ArchSig v0.6.1（`archsig.njk` — 現代和建築の世界）**
   - 世界観：**黒鉄（`#0e1318`）× 白練（`#fafaf8`）× 1px 格子グリッド × 和色ステータス灯（青磁 `verified` / 朱 `violated` / 山吹 `undetermined`）**。
   - 専用ヘッダー：`Why` / `Features` / `Architecture` / `Quick Start` / `SKILLs` / `Docs` の6項目＋右端に `EN/日本語` と和紙色の `Research (AAT) ↗` 切替チップ。
   - プロダクト6面（フル幅建築レイアウト）＋ Docs ハブ7面（`docsLayout: true` で左サイドバー `_data/archsigNav.json` を自動表示）。

## 2. 言語設計（100% 日英対称）

- 英語をルート（canonical）、日本語を `/ja/` プレフィックスとする。
- Eleventy フィルタ `altLangUrl` が URL から対になる言語ページを自動算出し、`<link rel="alternate" hreflang="...">` とヘッダーの `EN / 日本語` トグルを自動生成する。
- 全ページで front matter に `lang: "en"` または `lang: "ja"`、`order`、`llmsLabel` を設定する。

## 3. Site A / Site B 並列実装のためのページ契約

### Site A（SHIGURE モノグラフ章ページ）の front matter 契約

`website/src/aat/<slug>/index.md`（EN）および `website/src/ja/aat/<slug>/index.md`（JA）を作成するだけで、左サイドバー・右自動TOC・KaTeX・前後章ナビ・日英切替がすべて自動で有効になる。

```yaml
---
layout: research.njk
lang: en # or ja
navSection: aat
monographLayout: true
katex: true
title: "Chapter 11: Relative Repairs — Ariadne"
description: "..."
eyebrow: "Part IV · Chapter 11"
order: 111
llmsLabel: "AAT Ch. 11: Ariadne Relative Repairs"
leanStatus: "proved" # optional: proved | packaged | statement-only
sourcePath: "docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md"
---
```

### Site B（ArchSig プロダクト／Docs ページ）の front matter 契約

`website/src/archsig/.../index.{html,md}`（EN）および `website/src/ja/archsig/.../index.{html,md}`（JA）を作成する。Docs 配下は `docsLayout: true` を指定すると左サイドバーと前後ナビが自動で有効になる。

```yaml
---
layout: archsig.njk
lang: en # or ja
navSection: docs # overview | why | features | architecture | quickstart | skills | docs
docsLayout: true # true for /archsig/docs/**
title: "Unified DSL & I/O — ArchSig v0.6.1"
description: "..."
eyebrow: "DOCS // UNIFIED DSL"
order: 212
llmsLabel: "ArchSig Docs: Unified DSL & I/O"
---
```

## 4. `order` 採番規約（`sitemap.xml` / `llms.txt` 表示順）

- `0–9`: ポータル（`/`=0, `/ja/`=1）および Outreach（`/outreach/`=5, `/ja/outreach/`=6）
- `10–19`: Vision（`/vision/`=10, `/ja/vision/`=11）
- `100–199`: サイトA AAT / SHIGURE（EN: 100〜149、JA: 150〜199）
- `200–299`: サイトB ArchSig v0.6.1（EN: 200〜249、JA: 250〜299）
