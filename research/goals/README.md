# Research GOALs

GOAL とは、研究で成し遂げたい能力や到達像である。通常は証明したい定理の一覧ではない。定義と改訂は人間の判断による。`$research-loop` は、active な GOAL に対して候補を探索し、四審判、Lean 検証または証拠固定、SCORE 監査、PR レビューを通して、GOAL の能力がどれだけ増えたかを積み上げる。`research mode: target-theorem` の GOAL では、GOAL の能力を代表する一つの大定理をカードに定義し、その証明を完了条件にしてよい。

各 GOAL の静的定義、固定 target statement、完了条件は、このディレクトリの GOAL カードを正本とする。active な GOAL は、サイクルの先頭で `$research-loop` または `$target-theorem-loop` が `goal defect` を検査する。必要な項目は末尾の「GOAL カードの型」にまとめる。カードの中に現れる NT 番号や大定理 G1-G8 は、[docs/note の AG 版考察ノート](../../docs/note/aat_ag_porting_bridges_grand_theorems.md)で定義する。

active threshold、current SCORE、proof state、サイクル履歴などの実行状態は、GOAL ごとの GitHub tracking Issue を正本とする。ループ実行中は GOAL カードを編集せず、改訂が必要なら tracking Issue または別 Issue に提案を残す。

## 命名規則

GOAL id は `G-<NNN>-<領域>-<テーマ>` とする。`<NNN>` は 101 から始まる3桁の
グローバル通し番号(領域をまたいで単調増加)、`<領域>` は `aat` / `sft` 等、
`<テーマ>` は短い kebab-case。略称には `G-<NNN>` を用いる。
旧形式 `G-<領域>-<テーマ>-<連番>` のカードは改名しない。

## active

- [G-150-aat-abstraction-redundancy-geometry](G-150-aat-abstraction-redundancy-geometry.md)
  (`engineering-discovery`。構造力学の剛性理論と代数幾何の橋渡しによる DRY 違反・多層防御・過剰抽象の幾何学的分離と、硬直化を解く最適中間抽象の逆算)
- [G-132-aat-visible-cycle-reflection](G-132-aat-visible-cycle-reflection.md)
  (可視閉路による既存修復障害の零性反映、整数補正と実貼り合わせ、有限判定と失敗入力)
- [G-sft-conway-01](G-sft-conway-01.md)

## draft（人間の確認待ち）

SHIGUREの研究到達像は[n1019](../../docs/note/n1019_shigure_representability_design.md)にまとめ、
次の四つのGOALに定める。意味保存射、保存条件と評価条件に相対的な解空間、
独立なAtlasとの観測比較を接続し、同じ原始構造から図式の補完・状態移送・
複数変更の相互作用・判定に必要な追加観測を導く。
係数拡張・表現・自然性と多項式特殊化は各GOALの証明義務として扱う。

- [G-139-aat-law-generated-relative-geometry](G-139-aat-law-generated-relative-geometry.md)
  (Lawから生成する相対Spec、任意担体・全Homを回復する意味再構成、全拡張分類・通常の代数性)
- [G-140-aat-semantic-change-category](G-140-aat-semantic-change-category.md)
  (非可逆な意味保存射、図式補完・経路・状態移送、評価条件に相対的なfiberと共通候補)
- [G-141-aat-coherent-repair-effectivity](G-141-aat-coherent-repair-effectivity.md)
  (変更の障害・全修復、Čech・cotangent・lim¹比較、有限計算、相互作用と全Artin検出)
- [G-142-aat-law-value-diagnostic-sheaf](G-142-aat-law-value-diagnostic-sheaf.md)
  (診断の族・合流、指定障害とAtlasによる全fiberの比較、頑健な判定と必要な追加観測)

依存はG-139→G-140→G-141の順になる。G-142の診断族はG-139を、
変更・判定の比較はG-140とG-141を使う。SHIGUREとAtlasはそれぞれの原始入力から構成し、
G-142 Fで両者の比較定理を証明する。具体的な特殊化は
[n1020](../../docs/note/n1020_shigure_polynomial_specializations.md)で同じ対象・射へ対応づける。

- [G-aat-quality-surface-03](G-aat-quality-surface-03.md)
- [G-sft-law-transport-01](G-sft-law-transport-01.md)
- [G-sft-deformation-01](G-sft-deformation-01.md)
- [G-sft-ensemble-01](G-sft-ensemble-01.md)

## completed

- [G-149-aat-evolving-vocabulary-bridges-and-governance-stability](G-149-aat-evolving-vocabulary-bridges-and-governance-stability.md)
  (`proved-on-the-way`。印付き対象の像の同型類数 $\rho_1(F_w, T)$ の全有限局所環条件により、設定 A（`n1039 §17.1・§17.7` 北極星候補 Ⅰ の $(3)\Rightarrow(2)$（非簡約群商 $[\mathbb{A}^m/\mathbb{G}_a]$ を含む）と `G-143 §23.1` の壁を越える共通有限復元窓 `(G10)–(G11)`・中間代数スタック `(26)`）および設定 B（第 8 章 問題 8.10 の比較射込み有限構文完全性 `(27)`）を Cycle 5 で紙上完全証明し、最小正長 $\max(1,\beta)\le B_{\min}\le\max(1,\alpha+\beta)$ `(22)` と線束シフト族 `(29)–(30)` による全整数実現の最良性、ならびに 12 回保持・個別対応台帳不要の登録規約 `(31)` を確立、[レポート](../reports/G-149-aat-evolving-vocabulary-bridges-and-governance-stability.md))
- [G-148-aat-law-identification-privacy-and-abstraction-synthesis](G-148-aat-law-identification-privacy-and-abstraction-synthesis.md)
  (`grand-conjecture-forged`。共通空間での差の交わり回避 `(41)`（直和空間での部分空間の差回避 `(42)` と同値）に対する次元上界予想 P を Cycle 9 で確定、あわせて全素数 2 件（$\mathbb{F}_3^5$ Fourier 二次モーメント含む）・3 元 6 択 3 件・5 元 4 択 8 件の部分証明、2 元一般 3 件全数検査、出力・変位保存核の定量集約漏洩式 `(47)`–`(48e)` と非可換経路交換子解析、観測切替 `R16` の 5 件（列多重度 `(3,1,1)` を補完し最小 17 ビット確定）・3 件符号 `(54)`・原本保持下界 `(56)` を確立、[レポート](../reports/G-148-aat-law-identification-privacy-and-abstraction-synthesis.md))
- [G-147-aat-asymptotic-cost-and-arithmetic-batch-gap](G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md)
  (`grand-conjecture-forged`。端の最大高さ $D$ と錐の外の交点も含めた最大行列式 $\Delta$ による分割不能点の上界予想 `(68)`（全目盛凸包包含 `(70)`・単体錐上の切詰め交差数 `(71)` と同値）を Cycle 18 で確定、あわせて強い Hilbert 基底予想の 3 次元 5 面反例（定理 54）・二素数非巡回部分証明（定理 89・系 90）・全線形検査幅 $J \le H$（定理 100）・$D \le 2$ 完全解（定理 102）・局所読解誤差と圧縮／原本再読下界 $2^b 3^r \ge 3^L$（定理 111〜119）・単独復元 81 ビット下界（定理 120）の無条件定理群を確立、[レポート](../reports/G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md))
- [G-146-aat-degenerate-separation-and-finite-word-bounds](G-146-aat-degenerate-separation-and-finite-word-bounds.md)
  (`grand-conjecture-forged`。幅上限 $e$ 以下の全局部 Artin 試験での消滅関係計算可能性予想 (96) を Cycle 13 で確定、あわせて `n1037 予想 Q`・`n1038 P029` 反証および幅 $0,1,\ge n+1$・ガード分類・準アフィン退路喪失長の無条件定理群を確立、[レポート](../reports/G-146-aat-degenerate-separation-and-finite-word-bounds.md))
- [G-145-aat-lifting-comparisons-and-migration-gluing](G-145-aat-lifting-comparisons-and-migration-gluing.md)
  (`grand-conjecture-forged`。H2 直交 2 成分対として比較混合積の位数予想 A2 `(148)` と全対の平坦個体輸送持ち上げ予想 C2 `(162)–(163)` を Cycle 10 で確定、あわせて `n1039 R13` 全次数反証と一律最良倍率 2・二元二段単読全冪・Hall＋劣モジュラ発注式 `(173)` と最小履歴二分法 `(179)`・非有界自由階数・監査兼用式 `(183)` の無条件定理群を確立、[レポート](../reports/G-145-aat-lifting-comparisons-and-migration-gluing.md))
- [G-144-aat-change-containment-and-structural-decoupling](G-144-aat-change-containment-and-structural-decoupling.md)
  (`grand-conjecture-forged`。H2 直交 2 成分対として変更封じ込め予想 A `(16.3)` と三部門並列承認予想 B `(12.1)` 第三説を Cycle 13 で確定、あわせて一般可換 Artin 局所環上限 `(15.6)`・可換代数合流二分法 `(16.5)`・一成分完全解 `(16.14)`・一部門評価 `(17.4)` の無条件定理群と有限実働配備を確立、[レポート](../reports/G-144-aat-change-containment-and-structural-decoupling.md))
- [G-143-aat-future-equivalence-and-preemptive-choice](G-143-aat-future-equivalence-and-preemptive-choice.md)
  (`grand-conjecture-forged`。変更先行試験・多段階先読みなし選択・未来からの復元に関する大定理の予想 (29.2) を Cycle 8 で確定、[レポート](../reports/G-143-aat-future-equivalence-and-preemptive-choice.md))
- [G-138-aat-specified-repair-lifting](G-138-aat-specified-repair-lifting.md)
  (指定補正の錐障害、全解のtorsor、実Čech比較への接続、有限表示整数判定)
- [G-137-aat-safe-coarsening-order](G-137-aat-safe-coarsening-order.md)
  (全安全粗化の因子化順序、最粗元・join閉性・自然な極大元選択の存在判定)
- [G-136-aat-atlas-gluing-width](G-136-aat-atlas-gluing-width.md)
  (診断欠損の二領域貼り合わせ、真のセル交差の完全列、全有限観測幅の分離族)
- [G-135-aat-atlas-coefficient-fiber](G-135-aat-atlas-coefficient-fiber.md)
  (原始セルからの順像係数、fiber適合とtransgression、実Atlas欠損と診断保存)
- [G-134-aat-face-relation-subdivision](G-134-aat-face-relation-subdivision.md)
  (混在退化面の生成比較、台を保つ細分化・逆縮約、鎖ホモトピーと有限合成、実Law診断への同定)
- [G-133-aat-atlas-defect-composition](G-133-aat-atlas-defect-composition.md)
  (生成比較の合成、欠損の相殺・写像錐・Law分解、台署名の商と普遍性、有限多段比較)
- [G-131-aat-repair-observation-duality](G-131-aat-repair-observation-duality.md)
  (同じ実修復方程式からの観測十分性、既知情報の下での判定・数値補正の最適問い合わせ数)
- [G-130-aat-relative-repair-composition](G-130-aat-relative-repair-composition.md)
  (固定部分と全変更範囲を保つ実修復の局所合成、全修復・不能証拠・極小範囲の分類、内部辺分割)
- [G-129-aat-abelian-lifting-obstruction](G-129-aat-abelian-lifting-obstruction.md)
  (`target-theorem-proved`。可換核からの局所係数・持ち上げ障害、全解と頂点での再同定による分類、指定三例を確定)
- [G-128-aat-minimal-compatibility-observations](G-128-aat-minimal-compatibility-observations.md)
  (適合性を決定する最小観測集合、適応的問い合わせの最悪時回数、有限構成と名前付き操作への適用)
- [G-127-aat-reversible-protocol-holonomy](G-127-aat-reversible-protocol-holonomy.md)
  (`target-theorem-proved`。可逆な名前付き操作のholonomy、変更群、持ち上げと有限判定、二つの指定例を確定)
- [G-126-aat-operation-preserving-repair-quotients](G-126-aat-operation-preserving-repair-quotients.md)
  (操作と観測を保つ修復商の分類、修復要求の合成、有限表からの判定と構成)
- [G-124-aat-local-semantic-reconstruction](G-124-aat-local-semantic-reconstruction.md)
  (`target-theorem-proved`。同じ局所読み取りによる実現・許容射・比較の再構成、
  有限決定性の判定、タグ変更族と二つのCS意味論への適用を確定)
- [G-125-aat-obstruction-diagnostic-bridge](G-125-aat-obstruction-diagnostic-bridge.md)
  (`target-theorem-proved`。採用入力族の既存Čech障害類とlaw-value診断の比較、
  整数補正による零性反映、reading変更に沿う類の輸送と障害判定の不変性を確定)
- [G-122-aat-full-geometry-normalization](G-122-aat-full-geometry-normalization.md)
  (`target-theorem-proved`。完全幾何での生成比較・冪等正規化と、比較を保つ変更の
  持ち上げ・反映、比較群の完全系列とlift fiberを確定)
- [G-121-aat-finite-decoder-representability](G-121-aat-finite-decoder-representability.md)
  (`target-theorem-proved`。有限decoderの対象・射の表示範囲、有限carrier正規化、
  無限supportと可算構文の表示限界を確定)
- [G-120-aat-comparison-information-loss](G-120-aat-comparison-information-loss.md)
  (`target-theorem-proved`。観測核による比較判定、生成比較の情報損失分類、
  冪等像・canonical正規化における反映・lift・fiber構造を確定)
- [G-119-aat-realization-comparison-idempotents](G-119-aat-realization-comparison-idempotents.md)
  (`target-theorem-proved`。比較と冪等完備化の交換、AAT三段への接続、
  canonical正規化の関手・自然性非対称・比較群準同型を確定)
- [G-118-aat-diagnostic-descent-transport](G-118-aat-diagnostic-descent-transport.md)
  (`target-theorem-proved`。入力表示変更に自然な比較分類、fixed firing、
  mixed transport、係数観測による情報損失を確定)
- [G-101-aat-atom-foundation](G-101-aat-atom-foundation.md)
- [G-102-aat-two-phase-obstruction](G-102-aat-two-phase-obstruction.md)
- [G-103-aat-canonical-resolution](G-103-aat-canonical-resolution.md)
- [G-104-aat-resolution-invariance](G-104-aat-resolution-invariance.md)
- [G-106-aat-transport-coherence](G-106-aat-transport-coherence.md)
- [G-107-aat-uniform-invariance-characterization](G-107-aat-uniform-invariance-characterization.md)
- [G-108-aat-geometry-reading-transport](G-108-aat-geometry-reading-transport.md)
- [G-109-aat-cross-stage-coherence](G-109-aat-cross-stage-coherence.md)
- [G-110-aat-doctrine-fiber-product](G-110-aat-doctrine-fiber-product.md)
- [G-111-aat-indexed-base-change-schema](G-111-aat-indexed-base-change-schema.md)
- [G-112-aat-exact-bottom-coverage](G-112-aat-exact-bottom-coverage.md)
- [G-113-aat-diagnostic-conservativity](G-113-aat-diagnostic-conservativity.md)
- [G-114-aat-refinement-base-change](G-114-aat-refinement-base-change.md)
  (`target-theorem-proved`。Gr4 O8–O9)
- [G-115-aat-upper-stage-lift](G-115-aat-upper-stage-lift.md)
  (`target-theorem-proved`。Gr4 O10–O11。upper solution の `IsIso` 決定は
  G-117 (i2) へ)
- [G-116-aat-idempotent-exchange-structure](G-116-aat-idempotent-exchange-structure.md)
  (`target-theorem-proved`。exchange 反例の背後の冪等正規化、raw failure
  classification、fixed finite witness。Gr4 を閉じるカードは作らない。G-114 /
  G-115 成分の同型判定は G-117 (i) へ)
- [G-aat-quality-surface-01](G-aat-quality-surface-01.md)
  (SCORE型。active threshold 15000に到達し、Cycle 106で区切った)
- [G-aat-quality-surface-02](G-aat-quality-surface-02.md)
- [G-aat-quality-surface-05](G-aat-quality-surface-05.md)
- [G-aat-quality-surface-06](G-aat-quality-surface-06.md)
- [G-aat-quality-surface-07](G-aat-quality-surface-07.md)

## inactive

- [G-aat-quality-surface-04](G-aat-quality-surface-04.md)
  (Cycle 130で研究終了。固定targetは未決着。semantic repair-gluingの問題は
  G-05・G-06を経てSAGAへ引き継いだ)
- [G-117-aat-lax-diagnostic-projector](G-117-aat-lax-diagnostic-projector.md)
  (`target-refuted`。実AdmCoreFiberの射で規定canonical正規化成分の自然性が破れ、
  (c)が偽。(d)–(i)は追行しない)
- [G-123-aat-realization-reconstruction](G-123-aat-realization-reconstruction.md)
  (Cycle 189で研究終了。固定targetは未決着。成果の上に後継G-124を立てた)
- [G-105-aat-structural-cover-invariance](G-105-aat-structural-cover-invariance.md)
  (`target-refuted`。全support生成では各sourceの成分がconeになりH¹が普遍的に零となる。
  反証記録と salvage reading はカードを参照)

## GOAL カードの型

モードごとに型を分ける。`score-phase`（省略時のモード）の必須項目と欠陥判定は
[探索型カードの検査基準](../../.codex/skills/research-loop/references/goal-card-contract.md)を、
新規の紙上・計算探索の標準である `engineering-discovery` の運用手順・テンプレート・査読基準は
[engineering-discovery-loop](../../.codex/skills/engineering-discovery-loop/SKILL.md) および
[GOAL カード・報告テンプレート](../../.codex/skills/engineering-discovery-loop/references/templates.md) を参照する。
既存の G-143〜149 で用いた旧標準 `conjecture-discovery` の参照は
[conjecture-discovery-loop](../../.codex/skills/conjecture-discovery-loop/SKILL.md) に維持する。
以下は新規の`target-theorem`カードの記載基準である。

### 適用範囲

この基準がmainへ導入された後に新規作成するtarget-theoremカードへ適用する。
導入前から存在するdraft・active・completedカードには、移行・削減・再監査を要求しない。
新基準への不適合を既存カードの`goal defect`としない。改名や既存draftのactive化を
新規作成とは扱わない。形式の判別と適用版の記録手順は
[targetカードの読み取り手順](../../.codex/skills/target-theorem-loop/references/target-goal-contract.md)にある。

### 必須の内容

**GOALカードは研究目標を書く場であり、実装の詳細設計ではない。**
何を明らかにし、何を構成・証明すれば達成となるかを定める。

カードは、研究目標の達成を判定するための次の5項目を持つ。見出しの表記は固定せず、
内容を統合して書ける。draftはactive化までに内容を確定する。

| 項目 | 書く内容 |
| --- | --- |
| 基本情報 | `id`、`status`、`research mode: target-theorem`、tracking Issueへの参照 |
| 研究目的 | 明らかにしたいことと、既存成果から進む点 |
| 固定target | 入力、対象の制限、量化対象・量化順、構成義務、結論 |
| 前提・構成台帳 | 前提の役割、必要な構成・証拠、その出所と使用先 |
| 完了条件 | 全義務の確定、必要な成果物と置き場所、固有のwitness条件、達成として認める結果、共通完了基準への参照 |

証明方針の概略、目標を特定する既存宣言の参照表、研究背景は必要な場合だけ追加する。`research aim`、
`core tension`、`rival`を独立の必須節にせず、研究目的で一度だけ説明する。
SCORE用項目と`not-applicable`、独立した`target proof strategy`は要求しない。

### 要求を一か所で定義する

各要求は一か所で定義し、成果物一覧・台帳・監査からは条項番号などで参照する。
targetを成果物欄へ全文再掲せず、台帳を第二の本文にしない。同じ条件を肯定形・禁止形・
停止条件として繰り返さない。レビューfindingは、その要求の定義箇所へ反映する。

共通の監査・anti-weakening・レビュー・停止規則は、読み取り手順が示す共通基準への
参照で適用する。カードには、このGOALで追加の特定が必要な条件だけを書く。
共通基準の適用版を追跡し、後日の更新で走行中の要求を暗黙に変えない。

### 固定targetの精度

各条項で、入力として受け取るもの、入力から構成するもの、独立に構成した結果について
証明することを区別する。等式・同型・保存・反映・存在・分類の違いを保持し、
一般定理と名前付き対象での具体的決定との接続を示す。

数学的な構成経路そのものが研究対象なら、その経路を固定する。同じ数学的要求を満たす
別の証明方法まで禁止しない。補題の分割・探索順、内部API、データ構造、実装手順などの
詳細設計はIssue／report側に置く。既存宣言やデータを固定targetの指示対象として
特定することと、その実装方法を指定することを区別する。

### 前提・構成台帳

| 対象・対応条項 | 役割 | 必要な構成・証拠 | 出所・使用先 |
| --- | --- | --- | --- |
| 前提や構成と、それを使う条項 | 入力として保持／一般定理の仮定／構成・放電義務 | targetの該当箇所を参照 | 何から得て、どの構成・保存則・結論で使うか |

同じ前提でも定理・経路ごとに役割が異なれば行を分ける。一般定理の仮定と、具体例で
その仮定を証明する義務を区別する。結論との循環が疑われる前提には理由と必要な確認を
書くが、全行へ定型的な「結論相当でない理由」を追記しない。
proof-useは対応する構成・保存則・結論へ指定し、全前提を全最終定理で直接使うことを
要求しない。既存の監査roleとの対応は読み取り手順で扱う。

### witnessと達成として認める結果

witnessを要求するときは、固定するデータと選択してよいデータ、評価する写像・成分・作用、
同じ例で同時に成立させる条件、一般定理との接続を特定する。「非退化な例」だけでは
足りない。作用元の非恒等性と作用の非恒等性などを区別し、独立の現象を理由なく
一つのwitnessへ束ねない。

命題の証明・反証のいずれも達成として認める条項は、成立と不成立それぞれに必要な
具体的証拠を事前に定める。不成立については反例の構成なのか非存在の証明なのかも書く。
それ以外の固定主張への反例は共通の反証停止規則で扱う。

### 実行記録の所在

実行・査読・merge 等の進行状態と履歴の置き場は、
[Workflow guideline「ドキュメントをステートレスに保つ規則」](../../docs/workflow/guideline.md#ドキュメントをステートレスに保つ規則)に従う。
台帳の実際の宣言対応はreportで記録する。先行成果の定義・宣言・参照版など、
固定targetを特定する情報はカードに残せる。棄却の経験から得た条件は、現在の要求として
一度だけ書く。ループ中にtargetを改める必要がある場合は人間の判断を求める。

### 追記とレビュー

文やfieldを追加するときは、次を確認する。

1. これがないと、どの誤読・誤判定が可能になるか。
2. 同じ要求がカードまたは共通基準に既にないか。
3. 要求を満たしたことを、何の証拠で判定できるか。
4. 研究目標の特定に必要な条件か、実装側で扱う詳細設計か。後者はカードへの追記を要求しない。

過去の発火実績は判断材料であり、発火の有無だけで採否を決めない。防ぎたい誤判定、
検出証拠、正当な研究の反復を不必要に止めないかを評価する。候補選定の時系列などの
特別な制約はanti-weakeningから自動的に追加せず、目的・固定時点・修正可能範囲を明記する。
行数上限は設けない。固有の数学的条件の不足と要求の多重掲載の両方を確認する。
