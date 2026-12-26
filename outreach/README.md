# Outreach

このディレクトリは、AAT / SFT / ArchSig の研究成果を外部へ展開するための出版素材を管理する。
記事本文、翻訳、公開前の下書き、記事用画像を置き、数学本文・Lean status・tooling仕様の source of truth にはしない。

## 構成

ブログの執筆・レビュー時は [ブログ執筆ガイドライン](../docs/outreach/guideline.md) を、
公開・配信・SEO・ソース配置の方針は [Outreach 公開・配信方針](../docs/website/OUTREACH.md) を参照する。

- `blog/hashnode/`: 英語記事(Hashnode ほか英語媒体向け、技術系)
- `blog/zenn/`: 日本語記事・下書き(Zenn ほか日本語媒体向け)
- `blog/medium/`: 思想系記事(Medium「Spec Z」向け、日本語原稿+英語公開版)
- `blog/assets/`: 記事用画像
- `paper/shigure/`: SHIGURE 論文（arXiv:2612.22869 / Zenodo DOI: 10.5281/zenodo.25205222 の日英原稿・LaTeX source・再現資料・公開記録）
- `paper/rising-sea/`: Rising Sea 基礎論文（arXiv:2609.27638 / Zenodo の日英原稿・LaTeX source・公開記録）
- `paper/saga/`: SAGA 論文（Zenodo 出版素材・LaTeX 原稿・bundle スクリプト）
- `monograph/`: AAT 数学本文（`docs/aat/algebraic_geometric_theory/`）から 1 本のモノグラフ PDF を自動生成するパイプライン（公開論文 `paper/` とは分離して管理）

公開 website の `/outreach/`（自前ブログ・論文個別ページ）は `website/src/outreach/` および `website/src/ja/outreach/` で管理し、`cd website && npx @11ty/eleventy` で静的生成する。

## 自前ブログの canonical 運用と Hashnode 英語拡散

- **自前公開（canonical）**: ブログ記事は `website/src/outreach/blog/<slug>/index.md`（EN）および `website/src/ja/outreach/blog/<slug>/index.md`（JA）に置き、画像は `website/src/assets/outreach/` でローカル配信する。
- **Hashnode 英語圏拡散チャネル（`blog.iroha1203.dev`）**: 既存 URL と外部被リンクを維持したまま英語圏向けの拡散先として運用する。新規または更新記事を Hashnode へクロスポストする際は、必ず Hashnode 側の **`canonicalUrl`** に自前記事の URL（`https://iroha1203.dev/outreach/blog/<slug>/`）を設定する。
- ここに置かれた `blog/hashnode/`・`blog/zenn/`・`blog/medium/` は外部媒体向けの原稿・アーカイブであり、公開サイトの記事ソースは `website/src/outreach/` 側にある。

研究上の canonical source は、記事からリンクしている AAT / SFT / tooling の各 source of truth とする。記事の記述がそれらを置き換えることはない。
