# 投稿・公開記録

共通基準: `docs/paper/guideline.md`。arXiv 要件: `docs/paper/arxiv.md`。
空欄および「未記録」は未確認・未計測として扱う。

- 状態: published
- 投稿先・種別・カテゴリ・資格: arXiv（cs.SE）・Zenodo（再現パッケージおよび公開資料）
- 公式要件の確認日・URL・変更点: `docs/paper/arxiv.md` に準拠（要旨上限 1,920 字、`en/arxiv-abstract.txt` は 1,786 字）
- 原稿 commit / 未コミット差分の有無 / source manifest hash: `afdcc0001`（`main`、直前の最終調整 commit `0b9de3d48`）。`paper.json` 対象の原稿一式（34 ファイル）に未コミット差分なし。`source_sha256` `8abf84f39353429de39b2754b4405cecb2f4d6dad24f4e15e4f9e0c30ffc5bca`、`bib_sha256` `c24551db880bcd6d451dd37d7b6c4b454012e48b8e798670aab19014b4ec9003`
- 処理系の版・TeX 資源・OS / ビルド手順・記録: `paper.json` 指定環境 = Tectonic 0.16.9 / TeX Live 2025（`en/README.md` の手順に従いビルド）
- 投稿用 ZIP / PDF / metadata の hash: 未記録
- 文献全件確認の対象・結果・確認者: `references.csv` で管理（`0b9de3d48`・`afdcc0001` にて照合・`bib_sha256` 統一済み）
- 主要主張・数値・図表の証拠対応: `claims.md` および付録 A（Lean 対応）・付録 B（再現手順）に記載
- 独立レビューの対象 hash・担当・結果・指摘解消: 別モデルレビューおよびセルフレビュー指摘を反映（`45a9f3df1`・`7bf19644a`・`0b9de3d48`）
- 読者向けレビューの対象 hash・担当・本文の理解を妨げた箇所と修正後の確認: 序論の主要成果一覧拡充・組版改善（`0c5d9e00c`）および各部の通読確認を反映
- 論文の語彙確認（原稿・完成 PDF）の対象・担当・内部用語の修正と残す識別子の配置理由: `vocabulary.md`・`en/README.md` の用語対応表に沿って確認。Lean 宣言名・再現パッケージの相対パスは付録 A・付録 B に照合用として記載
- 自動検査結果 / 残った検出候補の箇所・確認理由: `python3 outreach/paper/_tools/paper.py check outreach/paper/shigure/paper.json` findings 0（2026-12-20 確認、`source_sha256` `8abf84f39353429de39b2754b4405cecb2f4d6dad24f4e15e4f9e0c30ffc5bca`）
- 完成 PDF 全ページ目視の対象 hash・担当・結果: 人間の著者が最終確認のうえ投稿・公開を完了（PDF hash は未記録）
- 日英内容・定理番号・数値・引用の対応: `ja/*.md` と `en/*.tex` の対応・定理番号・参照を整合させて組版（`en/README.md`）
- AI 開示の照合: `ja/appendix-d-ai-disclosure.md`・`en/appendix-d-ai-disclosure.tex`・`ai-use.md` を整理済み（`0b9de3d48`）
- 著者・所属・題名・要旨・版・識別子・license の照合: 題名 *SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry*、著者 Hiroyuki Nakahata（ORCID `0009-0008-5928-0234`）、Zenodo DOI `10.5281/zenodo.25205222` を本文および公開先に反映済み
- 人間の著者による最終確認・日付: 2026-12-20（人間の著者により arXiv・Zenodo の公開完了を確認）
- 投稿先生成 preview の hash・確認者・結果: 人間の著者が確認のうえ公開（preview hash は未記録）
- 実際の投稿日時・識別子: 2026-12、arXiv `2612.22869` / Zenodo record `25205222`
- 公開 URL・DOI / arXiv ID・版:
  - arXiv: https://arxiv.org/abs/2612.22869 （**arXiv:2612.22869**、`cs.SE`）
  - Zenodo: https://zenodo.org/records/25205222 （DOI: `10.5281/zenodo.25205222`）
  - 公開サイト掲載: https://iroha1203.dev/outreach/ ・ https://iroha1203.dev/ja/outreach/ （PR #8367）
- 公開後に取得した source・PDF の hash・照合結果: 未記録
