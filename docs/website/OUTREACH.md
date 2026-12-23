# Outreach 公開・配信方針

この文書は、`iroha1203.dev/outreach/`（日本語: `/ja/outreach/`）を一次発信の母艦として運用するための、
ブログ記事・論文個別ページ・外部チャネル・ソース配置・描画・OGP・SEO の恒久方針を定める。

公開サイト全体の技術構成と編集規律は [Website 編集ガイドライン](guideline.md)、
全公開ルート一覧は [Website Sitemap](SITEMAP.md)、
記事本文の執筆・レビュー基準は [ブログ執筆ガイドライン](../outreach/guideline.md)、
論文の作成・検証工程は [論文作成ガイドライン](../paper/guideline.md)、
横断作業規律は [Workflow guideline](../workflow/guideline.md) に従う。

## 1. 基本方針

- `https://iroha1203.dev/outreach/`（EN）および `https://iroha1203.dev/ja/outreach/`（JA）を、
  自前ブログ記事と論文個別ページをセットで読める **一次発信の母艦（canonical）** とする。
- 論文・解説ブログ・理論本文（`/aat/**`）・ツール文書（`/archsig/**`）を相互リンクで結び、
  読者が研究と実装を行き来できる構造を保つ。
- 記事・論文個別ページは、AAT 数学本文・Lean 形式化ステータス・ArchSig 実装仕様の
  source of truth を置き換えない。主張の成立範囲と証拠区分は各分野ガイドラインに従う。

## 2. チャネル別の役割分担

| チャネル | 役割 | 備考 |
| --- | --- | --- |
| `iroha1203.dev/outreach/`（EN / JA） | 一次発信の母艦（canonical 正本） | 自前ブログ記事と論文個別ページを静的配信 |
| arXiv / Zenodo | 論文および再現パッケージの正本 | 論文個別ページから公式リンクで接続 |
| Hashnode（`blog.iroha1203.dev`） | 英語圏向けの拡散チャネル | 既存 URL・被リンクを維持し、`canonicalUrl` に自前記事 URL を設定 |
| Zenn（`zenn.dev/iroha1203`） | 新規投稿を終了（ArchSig アドベントカレンダー完了まで） | `/outreach/` の主導線から外し、日本語記事は自前サイトへ一本化 |
| Medium（Spec Z） | `/outreach/` の収録・導線対象外 | 独立運用とし、`/outreach/` へ混ぜない |

## 3. 単一ソースとディレクトリ構成

原稿と公開面の二重管理を防ぐため、ソースの配置を次のとおり固定する。

| 対象 | 正本パス | 公開 URL |
| --- | --- | --- |
| ブログ記事（EN 本体） | `website/src/outreach/blog/<slug>/index.md` | `/outreach/blog/<slug>/` |
| ブログ記事（JA 本体） | `website/src/ja/outreach/blog/<slug>/index.md` | `/ja/outreach/blog/<slug>/` |
| 論文個別ページ（EN） | `website/src/outreach/papers/<slug>/index.md` | `/outreach/papers/<slug>/` |
| 論文個別ページ（JA） | `website/src/ja/outreach/papers/<slug>/index.md` | `/ja/outreach/papers/<slug>/` |
| カバー画像・記事用図表 | `website/src/assets/outreach/` | `/assets/outreach/...` |
| Hashnode 拡散用原稿 | `outreach/blog/hashnode/` | `blog.iroha1203.dev`（`canonicalUrl` で自前記事を指定） |
| 論文原稿・LaTeX・再現資料 | `outreach/paper/<paper-id>/` | arXiv / Zenodo |

- ブログ本文の本体は `website/src/outreach/blog/`（EN）および `website/src/ja/outreach/blog/`（JA）に置く。
- 外部媒体向け原稿としてリポジトリに保持するのは Hashnode 向け原稿（`outreach/blog/hashnode/`）のみとする。
- 画像アセットは `website/src/assets/outreach/` からローカル配信し、外部プラットフォームの CDN に依存しない。

## 4. ブログの収録範囲とリライト方針

- **収録対象**: **SAGA 以降（2026-07-02 以降）** の技術・研究記事（ArchSig アドベントカレンダーを含む）。
- **収録対象外**:
  - SAGA 以前の旧記事（2026年5月以前）は収録しない（`/outreach/` ハブにも掲載しない）。
  - Medium（Spec Z）の記事は収録しない。
- **過去記事のリライト**:
  - SAGA 以降の既存記事のうち読みづらい古い記事は、自前ブログへ収録する機会に
    [ブログ執筆ガイドライン](../outreach/guideline.md)（読者の理解順、独自略語の展開、リポジトリ知識からの独立、
    平明な文体、公開前レビュー）に沿って日英ともリライトしてから公開する。

## 5. 論文個別ページの構成

論文（`shigure`・`rising-sea`・`saga` および今後の公開論文）は、
`/outreach/papers/<slug>/`（JA: `/ja/outreach/papers/<slug>/`）に個別ページを設ける。

- **掲載内容**:
  - 論文タイトル、著者、公開日、種別、要旨、主要成果の要約
  - **arXiv / Zenodo（および再現パッケージ）へのリンク**
  - 引用用の書誌情報（BibTeX）
  - **関連ブログ記事一覧**（論文解説・背景・実装記録）
  - サイト内の理論本文（`/aat/**`）およびツール文書（`/archsig/**`）への導線
- **相互リンク**: 関連ブログ記事側からも、対応する論文個別ページへリンクする。

## 6. 数式・図表・OGP の表現規律

- **数式**: Eleventy + KaTeX パイプラインで描画する（`$...$`、`$$...$$`、`math` コードフェンス）。
- **Mermaid 図**: 実行時の Mermaid 描画スクリプトは導入せず、**PNG または SVG に変換した静的画像**として埋め込む
  （和紙背景になじみ解像度劣化のない SVG を優先し、複雑な図は PNG を使う）。
- **OGP（必須）**:
  - すべてのブログ記事・論文個別ページに OGP（`og:title`、`og:description`、`og:url`、`og:image`、`twitter:card` 等）を設定する。
  - ブログ記事の OGP 画像は **必ず各記事のカバー画像** を指定する。
  - OGP 用画像は 1.91:1（`1200x630` または `1600x840`）を基準とし、表示速度（LCP）を損なわないよう軽量化してローカル配信する。

## 7. SEO・配信基盤

### 重複コンテンツ対策（canonical）

- 新規英語記事は、まず `iroha1203.dev/outreach/blog/<slug>/` で公開したうえで、
  Hashnode へクロスポストする際に **`canonicalUrl`** へ自前記事 URL を設定する。
- 既存 Hashnode 記事をリライトして自前ブログへ収録した際は、Hashnode 側記事の `canonicalUrl` を自前記事 URL へ更新する。
- 既存 Zenn 記事については、自前ブログ側でリライトして構成・本文を刷新することで実質的な重複を避ける
  （必要に応じて Zenn 記事冒頭から自前記事への案内リンクを添える）。

### 構造化データ（JSON-LD）と学術検索

- **ブログ記事**: `BlogPosting`（または `TechArticle`）と `BreadcrumbList` の JSON-LD を出力する
  （`headline`、`description`、`image`、`datePublished`、`dateModified`、`inLanguage`、`author`（ORCID 付き）、`mainEntityOfPage`）。
- **論文個別ページ**: `ScholarlyArticle` の JSON-LD を出力し、`sameAs` / `identifier` で arXiv・Zenodo DOI と紐づける。
- **Google Scholar 重複防止**: 論文個別ページには `citation_pdf_url` などの Google Scholar 用 `citation_*` meta タグを出力しない
  （arXiv / Zenodo 側と Google Scholar 上で論文レコードが分裂するのを防ぐため）。

### 多言語 SEO・サイトマップ・フィード・AI 検索（GEO）

- **`hreflang` と言語切替の 404 防止**: 対応する他言語ページが実在する場合のみ `hreflang` と言語切替リンクを出力する。
  片側言語のみの記事が存在しても 404 リンクを生成しない。
- **URL スラッグとメタデータ**: `<slug>` は英語の短いケバブケースで日英共通とする。
  全ページに検索結果向けの `description`（目安: EN 120–160 字 / JA 80–120 字）を設定する。
- **`sitemap.xml`**: 全公開ページを自動収録し、記事の公開日・更新日を `<lastmod>` として出力する。
- **RSS / Atom フィード**: EN / JA 別のフィードを配信し、`<link rel="alternate" type="application/atom+xml">` で発見可能にする。
- **`llms.txt`**: 論文個別ページおよび自前ブログ記事を自動反映し、AI 検索からの参照先を `iroha1203.dev` に集約する。
- **公開後確認**: Cloudflare Pages への反映後、Google Search Console で `sitemap.xml` の送信と主要ページのインデックス状態を確認する。
