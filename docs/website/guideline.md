# Website 編集ガイドライン

この文書は、`website` と `docs/website` を編集するときの作業方針を定める。

## 位置づけ

- `website/` は Cloudflare Pages 向けの公開サイト（`https://iroha1203.dev/`）である。
- `docs/website/` は公開対象外の内部運用メモ置き場である。
- 公開サイトは **「2つの世界、1人の作者（Two worlds, one author）」** をコンセプトに、1つのドメイン下に独立した2つのサイトが同居する構成をとる:
  - **ホーム（ポータル）**: `/`（EN）・`/ja/`（JA）および `/outreach/`・`/ja/outreach/`
  - **サイトA：SHIGURE Research（和紙モノグラフ）**: `/vision/`、`/aat/**`、`/aat/status/`（および `/ja/` 対称ルート）
  - **サイトB：ArchSig v0.6.1（現代和建築プロダクトサイト）**: `/archsig/**`（プロダクト6面＋Docs 7面、および `/ja/archsig/**` 対称ルート）
- SFT は現在公開サイトから一時除外している（`docs/sft/` はリポジトリに保持、旧 `/sft/*` は `_redirects` で `/vision/` へ 301）。
- AAT の理論本体の一次ソースは `docs/aat/algebraic_geometric_theory/`（全7部24章＋付録A–E）、Lean 形式化は `Formal/SHIGURE/`、ArchSig v0.6.1 の一次ソースは `tools/archsig/` と `docs/tool/` である。

## 編集方針

- 全ページを **英語（ルート canonical）＋日本語（`/ja/` プレフィックス）** の完全対称で管理する。
- 公開本文は `docs/website/README.md` の Tone Guide に従い、防衛的な表現を避け、読者に向けて「何を読めるか」「何を理解できるか」「何が計算できるか」を肯定的に伝える。
- 主張範囲の規律（証明済み / 仮定つき / 観測 / 非結論）、`established / refuted / undetermined` の区別、未計測と計測結果 0 の区別を正確に保つ。
- 理論上の新しい主張は、先に `docs/aat/algebraic_geometric_theory/` または `docs/tool/` へ反映する。
- 公開ページのリンク先は公開ルートまたは外部参照に限る（`docs/website/` の内部メモへは誘導しない）。

## stack / path

- 配信物は純粋な静的ファイルで構成し、フロントエンドフレームワークや重い実行時 JS は導入しない。
- ビルドは **Eleventy（SSG）** で行う。`website/src/` が入力、`website/_site/` がビルド出力であり、`_site/` と `node_modules/` はコミットしない。
- ページ本文は front matter 付きの `src/**/index.html` または `src/**/index.md`（Markdown + KaTeX）で記述する。
- 5つの専用レイアウトを `website/src/_layouts/` で管理する:
  - `portal.njk`: ホーム（`/`・`/ja/`）および Outreach ハブ（`/outreach/`・`/ja/outreach/`）
  - `blog-post.njk`: 自前ブログ記事（`/outreach/blog/<slug>/`・`/ja/outreach/blog/<slug>/`）。カバー画像 OGP、`BlogPosting` + `BreadcrumbList` JSON-LD、自動 TOC、関連論文リンク、連載前後ナビを出力。
  - `paper.njk`: 論文個別ページ（`/outreach/papers/<slug>/`・`/ja/outreach/papers/<slug>/`）。`ScholarlyArticle` + `BreadcrumbList` JSON-LD（`citation_*` meta は出力しない）、公式要旨・目次、arXiv / Zenodo リンク、コピー可能 BibTeX を出力。
  - `research.njk`: サイトA（SHIGURE Research・和紙）。`monographLayout: true` で3カラム（左：7部24章ナビ、中央：本文＋KaTeX、右：自動TOC＆Leanアンカー）を有効化。
  - `archsig.njk`: サイトB（ArchSig v0.6.1・現代和建築）。`docsLayout: true` で左サイドバー付き Docs ハブを有効化。
- 言語切替（`altLangUrl` フィルタ）と `hreflang` は URL 規則（`/` ↔ `/ja/`）および `hasUrl` 実在チェックから自動生成し、片側言語のみのページでも 404 リンクを生成しない。
- `sitemap.xml`（`<lastmod>` 付き）・`llms.txt`・EN/JA 別 Atom フィード（`/outreach/feed.xml`・`/ja/outreach/feed.xml`）は Eleventy collections（`pages`・`blogEn`・`blogJa`・`papersEn`・`papersJa`）から自動生成する。
- 静的ファイル（`assets/`、`robots.txt`、`CNAME`、`_redirects`、`favicon.ico`、`.nojekyll`）は `eleventy.config.js` で passthrough copy する。
- アセットパスは相対パス（`{{ prefix }}assets/...`）を用いる。

## CSS 分割規律

- CSS は `website/src/assets/css/` に役割別ファイルで管理する:
  - `tokens.css`: 伝統和色トークン（和紙・墨・藍・青磁・朱・山吹・黒鉄・白練）、書体、サーフェス規則
  - `base.css`: リセット、アクセシビリティ、共通ヘッダー・ボタン・ステータス灯・世界切替チップ・言語トグル
  - `portal.css`: 50/50 スプリットポータル、Outreach 共通カード、Profile
  - `outreach.css`: Outreach ハブ（黒鉄ダークギャラリーのブログタブ・和紙の論文タブ・スポットライト）および論文個別ページ
  - `blog-article.css`: ブログ記事個別ページ（読書進捗バー・エディトリアル本文・Scroll-spy 目次・コードコピー・画像ライトボックス・連載ナビ）
  - `research.css`: 和紙3カラムモノグラフ、数学環境（Definition / Theorem / Proof / Obstruction）、Vision / Lean Status
  - `archsig.css`: 現代和建築 1px 格子グリッド、黒鉄ヒーロー、インタラクティブタブ、プロダクト面カード・表、Docs 2カラムシェル
  - `archsig-cycle.css` / `archsig-ui.css`: ArchSig の開発サイクル図・UI コンポーネント補助スタイル
- 1 ファイルが 800 行を超えたら分割を検討する。
- 書体の役割分担:
  - サイトA（和紙・研究）: 本文は serif（`Source Serif 4` / `Shippori Mincho`）、UI 要素は sans/mono。
  - サイトB（現代和建築・ツール）: 本文・UI は sans（`Inter` / `Noto Sans JP`）、コード・座標・ステータスは mono（`IBM Plex Mono`）。

## preview / 検証

```bash
cd website && npm ci             # 初回のみ
npx @11ty/eleventy --serve       # ローカルプレビュー
npx @11ty/eleventy               # 本番ビルド（警告ゼロを確認）
```

- PR 前には `npx @11ty/eleventy` が警告なく完了することを確認する。
- Playwright で主要ページ（PC/モバイル・EN/JA・リンク・overflow）を確認する（macOS サンドボックスで Chromium が固まる場合はサンドボックス外実行を使用）。
- PR 前の共通チェックは [Workflow guideline](../workflow/guideline.md) に従う。
