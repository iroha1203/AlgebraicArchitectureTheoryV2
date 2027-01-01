# Website Sitemap

この文書は、公開 website（`https://iroha1203.dev/`）の canonical route と役割の一覧である。
トラッキング Issue: `#7100`。
SEO 用の `sitemap.xml`・`llms.txt`・`hreflang` は Eleventy collections と URL 規則から自動生成される。

## 公開設定

- 公開ドメイン: `iroha1203.dev`（`https://iroha1203.dev/`）
- 言語方針: **英語（ルート canonical）＋日本語（`/ja/` プレフィックス）の 100% 対称構成**
- SFT は一時公開対象外（旧 `/sft/*` は `_redirects` で `/vision/` へ 301）

## 1. ホーム配下（ポータル：2つの世界、1人の作者）

| EN Route | JA Route | Layout | Role |
| --- | --- | --- | --- |
| `/` | `/ja/` | `portal.njk` | 50/50 スプリットポータル（左：SHIGURE Research / 右：ArchSig v0.6.1）＋ 下段に Featured Outreach & Profile |
| `/outreach/` | `/ja/outreach/` | `portal.njk` + `outreach.css` | 一次発信ハブ（論文個別ページ・自前ブログ記事一覧・Atom フィード導線） |
| `/outreach/papers/<slug>/` | `/ja/outreach/papers/<slug>/` | `paper.njk` | 論文個別ページ（`shigure` / `rising-sea` / `saga`：arXiv・Zenodo リンク、公式要旨・目次、BibTeX） |
| `/outreach/blog/<slug>/` | `/ja/outreach/blog/<slug>/` | `blog-post.njk` | 自前ブログ記事（SAGA 以降全 30 本・KaTeX・ローカル図表・JSON-LD・連載ナビ） |
| `/outreach/feed.xml` | `/ja/outreach/feed.xml` | Atom 1.0 XML | EN / JA 別ブログ Atom フィード |

## 2. サイトA：SHIGURE Research（和紙の世界）

ヘッダーナビ: `Vision` / `Monograph` / `Lean Status` ｜ 右端: `EN / 日本語` + `ArchSig Tool ↗`

| EN Route | JA Route | Layout | Role |
| --- | --- | --- | --- |
| `/vision/` | `/ja/vision/` | `research.njk` | Research Vision（`docs/research_goal.md` 同期） |
| `/aat/` | `/ja/aat/` | `research.njk` | SHIGURE Monograph トップ（全体像・問いから定理へ・全7部24章目次・PDF 導線） |
| `/aat/introduction/` | `/ja/aat/introduction/` | `research.njk` (`monographLayout`) | 序論（`introduction.md`） |
| `/aat/notation/` | `/ja/aat/notation/` | `research.njk` (`monographLayout`) | 共通記号（`notation.md`） |
| `/aat/ch01-atoms-laws-theories/` | `/ja/aat/ch01-atoms-laws-theories/` | `research.njk` (`monographLayout`) | Part I / Ch. 1: Atoms, Laws, and Theories |
| `/aat/ch02-models-and-morphisms/` | `/ja/aat/ch02-models-and-morphisms/` | `research.njk` (`monographLayout`) | Part I / Ch. 2: Semantic Objects and Morphisms |
| `/aat/ch03-contexts-and-local-models/` | `/ja/aat/ch03-contexts-and-local-models/` | `research.njk` (`monographLayout`) | Part I / Ch. 3: Contexts and Local Models |
| `/aat/ch04-coefficient-realizations/` | `/ja/aat/ch04-coefficient-realizations/` | `research.njk` (`monographLayout`) | Part II / Ch. 4: Coefficient Realizations and Semantic Recovery |
| `/aat/ch05-quantities-and-law-geometry/` | `/ja/aat/ch05-quantities-and-law-geometry/` | `research.njk` (`monographLayout`) | Part II / Ch. 5: Relative Geometry from Quantities and Laws |
| `/aat/ch06-families-and-moduli/` | `/ja/aat/ch06-families-and-moduli/` | `research.njk` (`monographLayout`) | Part II / Ch. 6: Families of Structures and Moduli of Realizations |
| `/aat/ch07-semantic-changes-and-composition/` | `/ja/aat/ch07-semantic-changes-and-composition/` | `research.njk` (`monographLayout`) | Part III / Ch. 7: Semantic-Preserving Changes and Composition |
| `/aat/ch08-constrained-changes-and-completions/` | `/ja/aat/ch08-constrained-changes-and-completions/` | `research.njk` (`monographLayout`) | Part III / Ch. 8: Constrained Changes and Diagram Completions |
| `/aat/ch09-quotients-symmetry-and-lifts/` | `/ja/aat/ch09-quotients-symmetry-and-lifts/` | `research.njk` (`monographLayout`) | Part III / Ch. 9: Quotients, Symmetry, and Classification of Lifts |
| `/aat/ch10-descent-of-realizations-and-changes/` | `/ja/aat/ch10-descent-of-realizations-and-changes/` | `research.njk` (`monographLayout`) | Part IV / Ch. 10: Descent of Realizations and Changes |
| `/aat/ch11-ariadne-relative-repairs/` | `/ja/aat/ch11-ariadne-relative-repairs/` | `research.njk` (`monographLayout`) | Part IV / Ch. 11: Relative Repairs — Ariadne |
| `/aat/ch12-deformations-and-obstructions/` | `/ja/aat/ch12-deformations-and-obstructions/` | `research.njk` (`monographLayout`) | Part IV / Ch. 12: Deformations, Singularities, and Obstructions |
| `/aat/ch13-fragments-and-globalization/` | `/ja/aat/ch13-fragments-and-globalization/` | `research.njk` (`monographLayout`) | Part IV / Ch. 13: From Finite Fragments to Globalization |
| `/aat/ch14-transport-along-readings/` | `/ja/aat/ch14-transport-along-readings/` | `research.njk` (`monographLayout`) | Part V / Ch. 14: Transport along Readings and Coefficients |
| `/aat/ch15-generated-comparisons/` | `/ja/aat/ch15-generated-comparisons/` | `research.njk` (`monographLayout`) | Part V / Ch. 15: Generated Comparisons and Normalization |
| `/aat/ch16-diagnostic-families/` | `/ja/aat/ch16-diagnostic-families/` | `research.njk` (`monographLayout`) | Part V / Ch. 16: Diagnostic Families and Obstruction Comparison |
| `/aat/ch17-occurrence-identity/` | `/ja/aat/ch17-occurrence-identity/` | `research.njk` (`monographLayout`) | Part VI / Ch. 17: Occurrence Identity and Observation Vocabulary |
| `/aat/ch18-partial-presentations/` | `/ja/aat/ch18-partial-presentations/` | `research.njk` (`monographLayout`) | Part VI / Ch. 18: Partial Presentations, Missing Data, and Open Domains |
| `/aat/ch19-observation-revision/` | `/ja/aat/ch19-observation-revision/` | `research.njk` (`monographLayout`) | Part VI / Ch. 19: Observation Revision, Invalidation, and Multi-Source Integration |
| `/aat/ch20-observation-sufficiency/` | `/ja/aat/ch20-observation-sufficiency/` | `research.njk` (`monographLayout`) | Part VI / Ch. 20: Observation Sufficiency and Selection |
| `/aat/ch21-repair-and-observation/` | `/ja/aat/ch21-repair-and-observation/` | `research.njk` (`monographLayout`) | Part VI / Ch. 21: Repair and Observation |
| `/aat/ch22-reconstruction-from-local-models/` | `/ja/aat/ch22-reconstruction-from-local-models/` | `research.njk` (`monographLayout`) | Part VII / Ch. 22: Reconstruction from Local Models |
| `/aat/ch23-finite-determination/` | `/ja/aat/ch23-finite-determination/` | `research.njk` (`monographLayout`) | Part VII / Ch. 23: Finite Determination and Minimal Realizations |
| `/aat/ch24-uniform-finiteness/` | `/ja/aat/ch24-uniform-finiteness/` | `research.njk` (`monographLayout`) | Part VII / Ch. 24: Uniform Finiteness of Polynomial Operations |
| `/aat/appendix-a-positive-logic/` | `/ja/aat/appendix-a-positive-logic/` | `research.njk` (`monographLayout`) | Appendix A: Positive Logic Deduction and Soundness |
| `/aat/appendix-b-coefficients-and-descent/` | `/ja/aat/appendix-b-coefficients-and-descent/` | `research.njk` (`monographLayout`) | Appendix B: Coefficients, Affine Constructions, and Descent |
| `/aat/appendix-c-homological-constructions/` | `/ja/aat/appendix-c-homological-constructions/` | `research.njk` (`monographLayout`) | Appendix C: Homological Constructions and Integer Obstructions |
| `/aat/appendix-d-finite-roots-and-stalks/` | `/ja/aat/appendix-d-finite-roots-and-stalks/` | `research.njk` (`monographLayout`) | Appendix D: Finite Root Schemes, Diagnostic Dimension, and Descent |
| `/aat/appendix-e-change-paths-and-costs/` | `/ja/aat/appendix-e-change-paths-and-costs/` | `research.njk` (`monographLayout`) | Appendix E: Change Paths, Migration Width, and Costs |
| `/aat/related-work/` | `/ja/aat/related-work/` | `research.njk` (`monographLayout`) | Related Work and Novelty |
| `/aat/status/` | `/ja/aat/status/` | `research.njk` | Lean 4 Verification Status（`Formal/SHIGURE/` 基準・全 221 定理対応索引を統合） |

## 3. サイトB：ArchSig v0.6.1（現代和建築のプロダクトサイト）

ヘッダーナビ: `Why` / `Features` / `Architecture` / `Quick Start` / `SKILLs` / `Docs` ｜ 右端: `EN / 日本語` + `Research (AAT) ↗`

### プロダクト面（6ページ × 日英）

| EN Route | JA Route | Layout | Role |
| --- | --- | --- | --- |
| `/archsig/` | `/ja/archsig/` | `archsig.njk` | Landing（ヒーロー・Law 解説・4 フェーズ開発サイクル図・3 ステップ・ダウンロード・各面導線） |
| `/archsig/why/` | `/ja/archsig/why/` | `archsig.njk` | Why ArchSig?（`WHY_ARCHSIG.{md,jp.md}`） |
| `/archsig/features/` | `/ja/archsig/features/` | `archsig.njk` | Features（5領域・32機能：スキーマ・観測・QAテスト設計・修復・複数PR・TLA+連携） |
| `/archsig/architecture/` | `/ja/archsig/architecture/` | `archsig.njk` | Architecture（三層分離・Unified DSL 7プリミティブ・Rust SHIGURE エンジン・`archsig.lock` SSOT） |
| `/archsig/quickstart/` | `/ja/archsig/quickstart/` | `archsig.njk` | Quick Start（最初の5分・K8s×TS×Terraform 3層横断デモ＋37ケース同梱アセット検証） |
| `/archsig/skills/` | `/ja/archsig/skills/` | `archsig.njk` | Bundled SKILLs（7本の同梱 SKILL ガイド・選択マトリクス・セットアップ） |

### Docs ハブ（左サイドバー付き・7ページ × 日英）

| EN Route | JA Route | Layout | Role |
| --- | --- | --- | --- |
| `/archsig/docs/` | `/ja/archsig/docs/` | `archsig.njk` (`docsLayout`) | Docs トップ（目的別読み順ガイド） |
| `/archsig/docs/concepts/` | `/ja/archsig/docs/concepts/` | `archsig.njk` (`docsLayout`) | Concepts（三層分離・SSOT/`archsig.lock`・`undetermined` 規律） |
| `/archsig/docs/dsl/` | `/ja/archsig/docs/dsl/` | `archsig.njk` (`docsLayout`) | Unified DSL & I/O（`.atoms` / `.law` / `.archmap` / `archsig.response/1`） |
| `/archsig/docs/use-cases/` | `/ja/archsig/docs/use-cases/` | `archsig.njk` (`docsLayout`) | Use Cases（全13シナリオ：仕様検証・QAテスト設計・複数PRマージ・本番セキュリティ監査・段階移行） |
| `/archsig/docs/tla/` | `/ja/archsig/docs/tla/` | `archsig.njk` (`docsLayout`) | TLA+ Bridge（`archsig tla export / ingest`・対応関係6区分） |
| `/archsig/docs/cli/` | `/ja/archsig/docs/cli/` | `archsig.njk` (`docsLayout`) | CLI Reference（16コマンド・終了コード・スキーマ） |
| `/archsig/docs/troubleshooting/` | `/ja/archsig/docs/troubleshooting/` | `archsig.njk` (`docsLayout`) | Troubleshooting（判定不能理由・計算上限・実運用ベストプラクティス） |
