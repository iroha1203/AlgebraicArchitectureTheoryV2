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

公開 website の `/outreach/` は `website/src/outreach/` で管理する。ここにある記事本文は公開サイトの実装そのものではなく、外部媒体向けの原稿・素材である。

研究上の canonical source は、記事からリンクしている AAT / SFT / tooling の各 source of truth とする。記事の記述がそれらを置き換えることはない。
