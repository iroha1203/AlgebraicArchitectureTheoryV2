# 統一アーキテクチャ IR・SHIGURE 向け自動変換・計算範囲

本書は、3 つの基本入力（`.atoms` / `.law` / `.archmap`）および `archsig.lock` から核が自動構成する **統一アーキテクチャ IR（Unified Architecture IR）**、IR から各内部計算バックエンド（SHIGURE 代数核・有限評価核・TLA+ ハブ）への **SHIGURE 向け自動変換規則**、適用条件検査・判定不能（`undetermined`）規律、SHIGURE 計算上限、および決定論的キャッシュ再利用を定める。

> **設計の不変条件**: すべての計算コマンド（`verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff` / `tla`）は、例外なく本書の統一 IR を唯一の起点とする。バックエンド固有の別入力経路や専用行列 DSL を新設してはならない。

---

## 1. 統一アーキテクチャ IR（`UnifiedIR`）の構成

型検査済みの 3 入力 `(Schema, Law, ArchMap)` と `Lock` から、核は次の 8 コンポーネントから成る不変の `UnifiedIR` を構成する。行列・鎖複体・Čech 微分・Gröbner 基底・Hankel 行列・木分解バッグ・有限対称群の乗積表などの数学的対象はすべて、この IR からコンパイラが導出する内部生成物である。

| IR コンポーネント | 入力源 | 保持する情報 |
| --- | --- | --- |
| `ObjectModel` | `.atoms` + `.archmap` (`snapshot`, `subject`, `arrow`) | スナップショット別の対象集合、フィールド状態（`Known(val, origin)` / `Missing`）、所有階層（`owned by`）、内部矢印（`from` / `to`）、各要素の `ProvenanceRef`（`file:line`＋ロック済み `byte_span`） |
| `OperationSystem` | `.law` (`operation`) + `.archmap` (`trace`) | 名前付き状態遷移と分類（`UnguardedPolynomial` / `GuardedTransition` / `FiniteRelation` / `MultiSortLinear`）、有限語合成、型検査済みの観測入出力トレース表 |
| `VisibilityCover` | `.law` (`expose`, `view`) | 公開射影（`reads`）、追加公開候補と費用（`optional_reads`）、観測費用（`observe_cost`）、複数 `expose` パッチから誘導される Čech 被覆（頂点・重なり辺・三重重なり面）と共有境界変数集合。`expose` 未宣言時は同一 `support_fields` を持つ `invariant` を代表パッチへ縮約して標準被覆を自動生成（単体総数には固定上限 `max_cech_simplices = 32_768` を課し、超過時は `undetermined` / `resource_limit_exceeded`） |
| `ConstraintSystem` | `.law` (`invariant`) | `required` / `optional` 別の制約、適用ガード `when`、将来要求パラメータ（追加スカラー引数）、式クラス分類（`Finite` / `AffineZ` / `AffineQ` / `AffineFp` / `RationalHalfspace` / `Polynomial` / `General`） |
| `ChangeModel` | `.law` (`change`) | 変更対象フィールド、探索パラメータ、追加固定（`fix`）、更新式と個別費用（`allow`）、観測費用（`observe_cost`、整数剰余式 `rem` 含む）、目的評価条件（`goal` / `invertible`） |
| `CorrespondenceModel` | `.law` (`correspondence`, `migration`) | サービス/版/担当/解像度間の比較写像（`map`）・順方向状態リフト（`lift`）・定義域（`domain`）・操作語翻訳（`translate`）・語検証（`check_word` / `lift_word`）・保存対象（`preserve`）・有限対称変換生成元（`symmetry` / `transition` / `allow_symmetry`）・段階移行の一時橋結合（`bridge`）・段階状態（`phase`）・遷移ステップ（`step`）・同時幅・橋予算・探索上限 |
| `CandidateFamily` | `.archmap` (`candidate`, `interpretation`) | 確定事実と厳密分離された複数情報源の値競合候補および別名候補（`candidate alias`）、ならびに離散分岐・多項式制約付きパラメータ分岐族（`interpretation` / `branch`） |
| `DependencyGraph` | 上記全コンポーネント | `(source_anchor) ↔ (snapshot, subject, field) ↔ (Law 宣言) ↔ (導出ノード)` の双方向精密依存グラフ |

### `DependencyGraph` の一元化効果
すべての 7 プリミティブ宣言が統一 IR の同一フィールド・式ノードを参照するため、`archsig diff --impact` は無関係な宣言を fail-closed で巻き込まず、全バックエンドに対して精密な影響範囲（`invalidation_cone`）を算出できる。

---

## 2. 問題コンパイラと SHIGURE 向け自動変換（全 38 バックエンド対応表）

コンパイラは「コマンド × オプション × 対象 IR の構造特徴」から、以下の決定論的規則で内部バックエンドを自動選択し、数学的適用条件をコード上で明示検査する。利用者が内部バックエンド名を直接選ぶ必要はない。

### 2.1 `verify`（検証・部分評価・全語安全性・閉部分不能証明）

| 起動条件（コマンド / IR 特徴） | 自動選択バックエンド | 自動変換規則と計算内容・検算 | 条件外時の `undetermined` と `next_actions` |
| --- | --- | --- | --- |
| 対象スロット全観測済み・通常式（`--include-optional` 指定時は `invariant optional` も並走評価） | **基本 Evaluator ＋ 開領域 `open_domain` 検査** | 型付き評価、全称展開、具体的反例とソース位置の抽出。`--include-optional` 指定時は `invariant optional` の違反・未観測を非ブロッキング警告（`severity: "warning"`, `detail.role: "optional"`）および `certificates.optional_invariants` として併記し、全 `required` 成立時は `established`（exit `0`）を維持する。さらにコレクション/所有 `forall` と型全体 `forall x: E`（ファイバー条件付きを含み、フィルタ対象型個体が 0 件時は当該対象型の無条件 `complete` を要求）の `.archmap` `complete` 網羅を SHIGURE `OpenDomainSpec` で検証し、反例時は `refuted` 保存、未網羅時は過大一般化せず `undetermined`（`unobserved_dependency`）＋ `archsig record --complete ... --origin <origin>` を返却 | 欠測または `complete` 未網羅 → `unobserved_dependency` + `plan-obs --from <handle>` / `record --complete`；列挙上限超過 → `resource_limit_exceeded` + `adjust_limit` |
| 欠測スロット（`missing`）を含む対象 | **`partial`（三値論理・超評価・アフィン制限・4 量化階層）** | 明示不在（`none`）と未観測の分離、強 Kleene 三値評価、超評価/アフィン正規化比較、既存観測矛盾時の極小不整合集合（MUS）抽出、`quantifier_spec`（$E/U/G/Q$ および $G \iff U \wedge Q$ 検証・必要スロット極小横断集合）および `open_domain` / `affine_restriction` 接続 | 非対応補完クラス → `unsupported_completion_class` |
| `--all-words`（無ガード全域多項式、または有限制御ガード付き区分多項式 `operation` + `invariant`；`--op` 絞込・最小実現 `--on <h>` 対応） | **`safe_scheme`**（単一位置／有限制御位置直積昇鎖） | 対象エンティティ（`--entity`、単一時は自動選択）の `operation` 群（`--op` で部分集合指定可）と `invariant` 群を静的分類する。(a) 無ガード全域多項式操作、および (b) `when`・分岐・離散遷移が有限制御型（`Unit`/`Bool`/非再帰有限 `data`/`Option`/タプル）のみで閉じ数値更新・不変条件等式が多項式である有限制御区分多項式操作系では、制御位置直積 $C$（`|C| <= max_enum_points`）上の直積加群 $\bigoplus_{c \in C} R[x]$ で引き戻し昇鎖 $I_{c,0} \subseteq I_{c,1} \subseteq \dots$（記号的スカラー引数は引数単項式スライス展開）を計算し、安定語長 $m_0$・各制御位置の最大安全スキーム（非被約保持）・全制御位置×遷移の閉包恒等式・一様語長所属恒等式証明（`uniform_word_length_membership`）・最短反例操作列（実コード行範囲と元式上の順方向再評価検算付き）を算出する。`--dual-probe` 指定時は双対数接プローブ（$a + b\varepsilon, \varepsilon^2 = 0$、一次非被約性検査）を実行 | 数値変数・無限型依存 `when`/分岐 → `guarded_operation_requires_model_check` + `next_action: tla export`；`|C| > max_enum_points` → `resource_limit_exceeded` + `adjust_limit`；非単項 `Z` 有理分母補因子 → `unsupported_coeff_ring` |
| `--closed-scope --expose P1,P2,... --change C`（閉部分観測・外部未読） | **`open_repair`（不能証拠・非恒等輸送・周囲引き戻し）** | 複数エンティティ引数および閉局所 `expose` パッチ被覆から線形等式群の 2 次元セル複体（係数比・符号反転から導出する非恒等輸送 $\rho_e \neq 1$、および局所対象外の `required invariant` から導出する周囲拡張 `ambient_extension`）を構成し、双対汎関数 $\lambda$（$\lambda d^1 = 0, \lambda(\delta)=1$）・周囲引き戻し検証（`ambient_pullback_verified`）・外部反例・独立再評価・1-based `locations` を算出 | 非体係数（`Z`）→ `unsupported_coeff_ring`；非線形/境界漏れ → `applicability_condition_not_met` |
| `--from-diff <diff-handle> [--baseline <ver-handle>]`（単一パス増分再検証） | **増分プランナ（`verify/incremental`）＋上記各検証バックエンド** | `diff --impact` の `invalidation_cone` に含まれる影響宣言のみを再評価し、非影響宣言は先行 `verify` ハンドルの `verify_outcomes` から `eval_digest`（依存型・ネスト `data` 型/`is_finite`・`FnCall`・全 50 上限・スナップショット・`bindings`）の完全一致を検算したうえで継承統合する（`undetermined_*` は常に再評価） | 先行ハンドル不在・曖昧・ダイジェスト不一致・陳腐化 diff ハンドル → fail-closed（exit `65`） |

### 2.2 `solve`（修復・変更パラメータ探索・最適化・障害診断・将来要求耐性・構造再利用）

| 起動条件（コマンド / IR 特徴） | 自動選択バックエンド | 自動変換規則と計算内容・検算 | 条件外時の `undetermined` と `next_actions` |
| --- | --- | --- | --- |
| 有限域 `change` + `invariant`（固定条件 `if`/`match`/`implies` は静的特化） | **有限修復核（部品表現＋`scopes`）＋ 欠測時 4 量化階層（`partial`）** | 局所許容関係の結合から包含極小変更範囲（前後値不一致フィールド集合）・全解・一意性判定・候補復元・元式再評価検算を実行（有限 enum 初期値および `--optimize scope,cost` に対応）。有限ドメインの欠測が残る場合は `QuantifierHierarchySpec` で $E/U/G/Q$・$G \iff U \wedge Q$ を評価し、共通一意解（$Q$ 成立）なら `established`、全補完不能（`all_infeasible`）なら `refuted`、それ以外は `quantifier_hierarchy` 証跡と必要スロット極小横断集合を添えて `undetermined` を返却 | 列挙上限超過 → `resource_limit_exceeded`；未観測依存 → `unobserved_dependency` |
| `Z` アフィン等式・有界整数／差分不等式 `change` | **整数 SNF 核 ＋ 有界整数差分不等式核** | 等式系は $B=LA, d=c-Lx_0$ の SNF により特解＋全整数核を構成。有界整数・差分不等式（$x_i - x_j \le c$, $l_i \le x_i \le u_i$）は `CandidateSpace`（有界差分区間閉包）と `SolutionSet`（通常 Evaluator 全件再検査済み解集合）を厳密分離して全解・最小費用・矛盾サイクルを算出。解なし時は `integer_obstruction` を自動起動 | 上下限のない無限整数不等式系 → `integer_inequality_out_of_scope` |
| `Q` アフィン等式＋不等式（`<=`/`>=`/`<`/`>` 混合） | **有理半空間核（RREF 前消去＋狭義不等式）** | 既知有限量化を展開し、RREF 等式前消去と閉／開半空間交差を厳密有理消去で求解・Farkas/IIS 反証・具体点再評価 | 非対応量化 → `rational_change_quantification` |
| 多項式 `change` / `goal` / `invertible`（`Q` / `Fp` / `Z`＋有限離散 `Bool`/有限 `data` 混在；`Q`/`Fp` の `!=` は `invertible` 自動低下） | **`shigure_solve` + `preservation`（局所／全体消去自動切替＋再同定 groupoid）** | 4 族の保存残差イデアル・商環閉性・Rabinowitsch 可逆条件（`Q`/`Fp` の `!=` を `invertible` へ低下しアフィン `Q`+`invertible` は Gröbner なしで高速求解；`Z` の `!=` は fail-closed 維持）・複数 `expose` 閉アフィン修復に対する**アリアドネ局所消去表現（疎接続度に応じた局所／全体消去の自動切替）・木分解階層合成・第 2 段 IR 部分グラフ DAG キャッシュ・双対横断極小修復範囲**・有限行列修復の再同定 groupoid（$C_S^0$ 作用・$\ker d^0$・不能時 $\psi$）・有限離散＋数値混合問題の直交冪等（複製余代数）大域空性／枝分解・大標数 `Fp` 代数求解（Cantor-Zassenhaus）・非線形 `Z`/`Q` の素数冪局所反証および Hensel–Newton 単純根持ち上げ・解なし検算証拠・復元＆モデル再評価 | 局所障害・単純根の双方で判定できない非線形 $\mathbb{Q}/\mathbb{Z}$ 点存在 → `nonlinear_point_existence_out_of_scope`；パラメトリック `Z` 商環 → `quotient_ideal_out_of_scope` |
| `solve --from <handle> [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL] [--req-dir P=V]...`（構造再利用） | **Ariadne 不能証明書再利用 / 可動方向の像（`future_req`）再利用** | 先行 `solve` ハンドルに保存された Ariadne 不能証明書から `--allow-scope` / `--freeze` / `--change` による許可範囲変更後の可否を、あるいは `--future-req` の可動方向の像から `--req-dir` 要求方向変更後の可否を高速再判定し通常求解と 100% 一致させる（`--change` 省略可） | 構造・スナップショット不一致や非線形条件外 → 暗黙流用せず fail-closed / 通常求解フォールバック |
| `solve` が `refuted` 時の原因診断および重複交差診断（自動／`--diagnose`） | **`interaction` + `integer_obstruction` + `lift` / `artin` + `diagnostics`（塔 $\lim^1$・導来交差 $\mathrm{Tor}_1$・多者線形合意 $N$）** | (1) 閉条件の極小不成立部分族（`interaction`）、(2) `Z` 上で有理可解・整数不可解なら整数鎖複体 $C^\bullet$ から有限素数冪 $\mathbb{Z}/p^\alpha\mathbb{Z}$ 局所判定・最小素数法（`--rational-relax`）・CRT・離散 Hodge–Laplacian 調和下界を算出（`integer_obstruction`）、(3) 複数情報源の線形輪に対する共有線形形式・$\dim N$・ずれを診断、(4) 非線形 1 次／高次障害の syzygy 平方零リフト（`lift`）および普遍 Artin 試験（`artin`）、(5) 周期塔 $(D_n)$ の Mittag–Leffler 安定性と $\lim^1$（`tower_lim1_obstruction`）、(6) 複数 `invariant` 間の導来交差 $(I_1 \cap I_2)/(I_1 I_2)$（`derived_intersection_tor1_nonzero`）を診断 | 開条件絡みの相互作用 → `open_condition_in_interaction`；非 Noetherian 無限表示 → `non_noetherian_infinite_presentation`；次数/S-pair 上限超過 → `resource_limit_exceeded` |
| `--optimize`（許可範囲×観測費用） | **`repair_obs`（保存則・整数十分性・パレート）＋ アリアドネ双対極小範囲（`--optimize scope`）** | 体上の多パッチ閉アフィン系に対する `--optimize scope`（`cost 0` 常時許容内部変数と `cost > 0` 候補辺が混在する場合）ではアリアドネ局所消去＋第 2 段 DAG キャッシュ＋双対横断集合により再消去なしで全包含極小修復範囲を直接算出し、一般の `--optimize scope,cost`（有限 enum `allow` 含む）では各 `allow` の個別変更費用と `observe_cost`（線形結合および `rem(e, m)` 整数剰余観測を含む）から凍結範囲の三項保存則・整数剰余/自由障害分離・パレート前線を算出 | $d^1 d^0 \ne 0$ / 非可逆行列 → `applicability_condition_not_met` |
| `--future-req <inv>`（将来要求耐性） | **`multi_lift`（`future_req`）** | `<inv>` の追加スカラー引数を要求パラメータ `req_vars` ($t$)、`change` 調整変数を `internal_vars` ($z$)、`--req-dir`（省略時は標準基底方向）を要求接方向 $\tau$、`--compare-law` 群を表示比較先 `theory_comparisons` へ変換し、1 次持ち上げ障害 $[J_t\tau] \in \operatorname{coker} J_z$・可動方向の像（`solve --from` 再利用可能）・Fitting 小行列式滑らかチャート・表示変化時の失われる接方向を計算 | 非体係数 → `unsupported_coeff_ring` |
| `--each-violating`（単一エンティティ `change` で複数違反個体を一括独立修復） | **違反個体分離求解＋合成オーバーレイ全体再評価** | 対象スナップショット上の違反個体群（`fix <optional_invariant>` 含む）を自動特定し、各違反個体を独立に求解（`--jobs` 決定論対応・最小実デルタ優先ランキング）して互いに素なパッチを単一オーバーレイへ合成する。合成後にスナップショット全体で全対象不変条件および `fix <field>` を独立再評価し、結合制約違反や一部修復不能があれば偽 `established` を返さず fail-closed で `refuted` / `undetermined` とする。全件通過時のみ単一ハンドル（`verify --on` / `record --on` / `explain` 直結）を返す | `goal` / `invertible` / `when` / `fix <view>` 付き `change` → `undetermined` (`applicability_condition_not_met`)；結合制約違反・一部修復不能 → fail-closed（`refuted` / `undetermined`）；非単一エンティティ `change` や `--bind`/`--optimize`/`--why-not` 併用 → exit `64` |
| `--why-not <subject>.<field>=<val>`（完全パッチ照会） | **`basic_eval` + `shigure_solve`（代数時）** | 未指定スロットをすべて baseline 維持とする完全パッチ照会として、`fix`（フィールド・`view`）・`allow`（有限範囲および `Z`/`Q`/`Fp` 像到達性、未指定連動スロット固定による競合帰属を含む）・`goal` / `invertible`（`why_not_goal_violated`、自由パラメータ残存時は `goal` 等式の連立求解または `Fp` 全解走査）・保存 `invariant` を短絡せず検査。`established` 候補は独立オーバーレイ・多項式再評価で検算する（未実施の再評価に `verified=true` を付けない） | 未指定 `allow` スロットの欠測 baseline や `when`/不変条件の未観測依存 → `unobserved_dependency` + `missing_slots`；自由パラメータ下の非等式/非線形 `goal`/`invertible` → `nonlinear_point_existence_out_of_scope`；列挙上限超過 → `resource_limit_exceeded` |

### 2.3 `compose`（分担統合・複数 PR 合流・公開境界・内部置換・段階移行・解像度比較）

| 起動条件（コマンド / IR 特徴） | 自動選択バックエンド | 自動変換規則と計算内容・検算 | 条件外時の `undetermined` と `next_actions` |
| --- | --- | --- | --- |
| `--assemble`（複数担当スナップショット＋1 つ以上の `--correspondence` または `--join`） | **基本 `assemble` + `assemble_map` + 局所表復元 + `localize`/`diagnose`（対称時 `holonomy_h2`）** | 複数 `correspondence` の `map` 共有キー等式および `--join EntityA.field==EntityB.field` から個体同定・共有同値閉包・局所観測表からの大域モデルおよび操作グラフ結合を構成し、包含・再制限・操作自然性・全体 Law・Čech 診断を検証する。`symmetry` 節を含む可逆プロトコルでは各可視対称生成元の Holonomy 中心化群リフトと $H^2(H, K)$ 一貫群切断（`symmetry_lift_h2_obstruction`）も追加検証 | 公開不足 → `visibility_insufficient` + `next_action: compose --visibility` |
| `--merge`（2 本の並行変更 / PR） | **`diagram`** | 可換図式補完・全辺の保存義務・操作語翻訳合成一致・合流パラメータ復元・全頂点/全辺再評価検算 | 商環適用外等 → `quotient_ideal_out_of_scope` |
| `--merge`（3 本以上の並行変更、または `--expose` 3 パッチ以上＋`symmetry` 付き `--correspondence` 群、または可逆 `symmetry` 付き `--correspondence`） | **`multi_lift`（`triple_lift` / `nonabelian_overlap`）/ `holonomy_h2`** | (a) 3 本以上 PR ハンドル合流では、ペアワイズ・三者衝突をすべて検証して偽 `ESTABLISHED` を防ぎ、`--change` 周囲調整空間上で標数 $2, 3$ でも除算なしの 2 変更混合 $u_{ij}$ と 3 重持ち上げ障害 $\mathfrak{o}_3$ を算出。(b) 3 パッチ以上 `expose` と `symmetry` 付き `correspondence` では有限対称群 $G$ と 3 重重なりコサイクル $c_{ijk}$ を検証。(c) ハンドルなし・`symmetry` 付き可逆プロトコル（フェイルオーバー・冗長構成等）では全域木 Holonomy 群・中心化群積 $K = \prod_j C_j$・$H^2(H, K)$ 群切断を判定 | 非体係数（`triple_lift`）→ `unsupported_coeff_ring`；有効降下/全単射プロトコル不成立 → `applicability_condition_not_met` |
| `--visibility`（1 つ以上の `--expose`＋`--change`） | **`visibility`** | 複数 `expose` の `reads`（現在公開）と `optional_reads`（追加公開候補・費用）および重なり共有読取りから、対象スコープ内の許容変更全体での実像上因子化（整数では実像と周囲格子延長を分離）、共有照合の偽一致反例、包含極小・費用最小の追加公開セットを算出 | 非線形無限域 → `nonlinear_point_existence_out_of_scope` |
| `--internal-replace`（共有境界 `--expose`＋`--before-law` / `--after-law`＋任意 `--correspondence` / `--change`） | **`open_repair`（`internal_replace`）** | `--expose` を `shared_vars`、`--before-law` を `before_side`、`--after-law` を `after_side`、`--change` を許容スコープ、`--correspondence` を細分化・厳密同型対照へ変換し、境界外への Law 依存漏れ検出・内部変数消去による共有関係一致検証・具体的反例/障害 finding を算出 | 境界漏れ / 非線形 / 非体 → 理由付き `undetermined` |
| `--migrate`（`migration`＋単段または多段 `--correspondence C1,C2,...`） | **`path` + `transfer` + `migration_plan`（`groupoid` / `protocol`）+ `diagnostics`（塔 $\lim^1$）/ `holonomy_h2`** | (a) `bridge ... between a and b` と制約から `named_bridges`（同時変更幅・最小橋集合）を構成。(b) `phase` と `step ... from p1 to p2` から `state_graph` を構成。(c) フェーズ遷移グラフ／相互作用ハイパーグラフから木分解と `TreeGroupoidAlgoSpec`（`groupoid`）を構成し、等費用代替最適経路と射・合成閉性・費用不変性を検証。(d) フェーズ `when` ガード（中間フェーズを含む）または `via <op>` を伴う移行では `ProtocolExecutionSpec`（`EnlargedProtocolExecutionPath`）へ落とし、長さ 1 直接切替の禁止検証と `1..=max_steps` 合法実行列を探索（安全な多段経路が存在しつつ危険な直接ステップが宣言されている場合は候補から危険直接ステップを除外して `warning` `protocol_direct_switch_rejected` を付与）。(e) `correspondence` 鎖から `transfer` / `path` を検証し、先頭左型と末尾右型が一致する周期連接列では制限の塔 $(D_n)$ の有限段可解性・Mittag–Leffler 条件・$\lim^1$ 大域整合障害（`tower_lim1_obstruction`）を、`symmetry` 節を含む可逆プロトコルでは Holonomy 群・$H^2(H, K)$ 群切断（`symmetry_lift_h2_obstruction`）を検査 | `max_steps` / `max_length` 未指定の無界探索 → `unbounded_search_out_of_scope` + `--max-steps` 提案；違法直接切替のみ → `refuted` (`protocol_direct_switch_rejected`); 非多項式/スカラー引数 → `applicability_condition_not_met` |
| `--compare-reading`（`--coarse` / `--fine` の 2 つの Law モジュールまたは `expose` 被覆＋細分化 `--correspondence`＋任意 `--coeff-target`） | **`diagnostics` + `atlas` + `integer_obstruction`（零性反映・調和下界・定義域膨張・スペクトル一致）** | 粗・細それぞれの複数 `expose` パッチ被覆から Čech nerve（chart / edge / face）と整数鎖複体 $C^\bullet_{\text{fine}}, C^\bullet_{\text{coarse}}$（$d^0, d^1$）、および `--correspondence` から細分化比較写像 $f^\bullet: C^\bullet_{\text{fine}} \to C^\bullet_{\text{coarse}}$ を自動導出する。係数変更（`--coeff-target`）・層別・Mayer–Vietoris・解像度細分化の保存条件・修復ファイバー同型、写像錐カーネルによる零性反映と離散 Hodge–Laplacian 双対周期下界に加え、線形同次 `when` ガード付き `operation` がある場合はモジュラ係数変更時の定義域交差膨張 $U_S \cap V_S / (U \cap V)_S$・値写像降下破綻（`modular_domain_expansion_leak`）を、無ガード線形自己準同型 `operation` がある場合はフレーム不変特性多項式（重複度を含む完全一致および無平方一致 `spectral_mode_mismatch`）を自動診断（不変条件なしのモジュール対でも起動可） | 非連結グラフ → `disconnected_graph_out_of_scope`；`Z` 層別適用外 → `diagnostics_stratification_out_of_scope`；上限超過 → `resource_limit_exceeded` |

### 2.4 `triage`（競合トリアージ・別名／文脈同値性解析）

| 起動条件 | 自動選択バックエンド | 自動変換規則と計算内容・検算 | 条件外時の `undetermined` |
| --- | --- | --- | --- |
| 既定（`Snapshot.candidates`＋任意 `--target`；数値・`Bool`・有限 enum・有限 `Text` 候補集合対応） | **`multisource`** | 対象ルール（`--target`、省略時は全 `required invariant`）を根拠目標とし、候補確認コストは Law の `observe_cost`（未指定は全候補一律 `1`）で総関数化する。`Text` 型候補スロットは観測・候補に出現する有限文字列集合を座標別 `text_codecs` で双射写像して同一エンジンへ載せる。ペアワイズ整合と 3 源以上の高次構造衝突（全包含極小衝突集合 MUS）、最小根拠セット・最小費用化・検証後安定性・優先度（`high_llm_candidate` → `medium_conflict` → `low_unverified`）と 1-based 行範囲、ならびに `record --adopt` 可能な採用候補 `payload.assignments` を算出 | 候補上限超過 → `resource_limit_exceeded` |
| `--compare <SNAP1> <SNAP2> [...]`（複数観測スナップショットの分裂・判定反転抽出） | **マルチ観測者比較（`triage/compare` ＋ `basic_eval`）** | 2 つ以上のスナップショット間で共通スロットの観測値・由来と各スナップショットの `verify` 判定（判定反転の有無 `flips_verdict`）を突合し、分裂スロットを判定反転優先でランク付けした `multisource_conflict`（`detail.kind = "observer_disagreement"`, `subject`, `field`, `type`, `flips_verdict`, `has_static_anchor`, `sources`, `observations`）、採用候補 `candidates[]`（3 観測者以上では多数決合意候補を含む）、および `confirm_observation`＋`record --adopt` の `next_actions[]` を算出（全スロット一致時は `established` / exit `0`） | スナップショット不足・未存在・`--aliases` 競合 → exit `64` / `65` |
| `--aliases`（`candidate alias a == b`＋任意 `--correspondence` / `--expose` / 単項 `when` ガード付き `operation`） | **`occurrence` + `quotient_norm`（全域化・正規化切断・$K_Y$）** | `candidate alias` を同一視要求 `identity_requests` へ変換し、`--expose` を初期読み出しとして文脈同値・最粗健全商を計算する。対象 sort に単項 `operation` がある場合は Reachable 状態閉包上で `when` ガード未定義（$\bot$）を区別する全域化商区間（`guarded_op_domain_conflict`）と、商上の可換代表元切断・冪等正規化可否（`normalization_section_missing`）および端点自己同型核 $K_Y$ による情報損失（`normalization_info_loss`）を厳密判定する | 分割/ステップ上限超過 → `resource_limit_exceeded`；未観測スロット依存 → `unobserved_dependency` |

### 2.5 `plan-obs`（最小観測・目標粒度・適応絞り込み・操作グラフ決定・最小線形実現・QA テスト設計）

| 起動条件 | 自動選択バックエンド | 自動変換規則と計算内容・検算 | 条件外時の `undetermined` |
| --- | --- | --- | --- |
| `--from <handle>` / 不足観測計画（欠測追跡） | **基本 `needed` + `observe` + `partial`（`quantifier_hierarchy`）** | 不足スロット一覧、対象フィールド別 `observe_cost` 照合、修復「可否判定」vs「具体割当確定」それぞれに必要な最小追加読取りに加え、有限補完族がある場合は 4 量化階層 $E/U/G/Q$・$G \iff U \wedge Q$・必要スロット極小横断集合を付与 | — |
| `--op-graph [--snapshot ID] [--expose DECL]... [--law-module MOD]`（操作グラフ有限決定） | **操作グラフ決定（`op_graph_determination`）** | 有限状態操作グラフ上で分離不足（$j$ 非全射: `op_graph_separation_deficit`）と延長障害（$j$ 非単射・3 頂点道反例等: `op_graph_extension_obstruction`）を分離診断し、最小追加観測を提示 | ガード付き・無限域等 → `applicability_condition_not_met` |
| `--interpretation <id>`（任意 `--change` / `--target` / `--goal` / `--observe` / `--adaptive` / `--max-strata`） | **`robustness` + `chevalley` + `observations` + `repair_obs`（`adaptive`・同値分割重複排除・到達不能枝刈り）+ `diagnostics`（スペクトル・モノドロミー）** | `--change` で探索空間 $C$、`--target` で評価目標、`--goal detect\|decide\|repair\|identify` で目標粒度、`--observe K=V` で既知観測によるファイバー絞り込みを与える。(1) 候補空間非空性・3 量化・全係数安定性（`robustness`）、(2) パラメータ制約付き分岐族の 4 領域分類（`chevalley`）、(3) 目標粒度別の割れ数・最小費用観測集合・共通最小編集復号（`observations`）、(4) `--adaptive` で同値分割重複排除・到達不能層枝刈り付き最適決定木（ユーザー分岐名付き描画・最適第 1 手 `Next Actions` 先頭配置）、(5) 単一スカラーパラメータ分岐×線形遷移のモノドロミー診断 | 空ファイバー（整合分岐 0 件）→ `verdict: "undetermined"`（`empty_interpretation_fiber`）＋ `proof_scope.vacuously_true_empty_fiber = true`；非線形/層別上限超過 → 理由付き `undetermined` |
| `--from-trace <trace_id>`（`--max-state-dim N` / `--predict` / `--compare` / `--check-minimality`） | **`hankel_realization`** | 語長 $2N-1$ 入出力トレース表から到達性・可観測性・最小線形実現復元・再評価検算・`--predict` ホールドアウト語予測・`--compare` 同型/最短分離語特定を実行。復元モデルは再利用可能ハンドルとして永続化し、`verify --on --all-words` / `solve --on` / `tla export --on` / `plan-obs --test-cases --on` / `record --on` へ直結 | 必要語長 $2N-1$ 不足 → `unobserved_dependency`；非線形操作 → `applicability_condition_not_met` |
| `--check-fibers`（`--expose`＋`--target`＋`--snapshot`） | **対応表十分性検査核（有限標本スコープ明記）** | 指定した観測読取り（`--expose`）が同一値なのに `--target` ルール判定（または `--goal`）が割れる反例対を検出。有限スナップショット標本検査は `scope_kind: "bounded_model_check"`, `bounded: true` として誇大報告を防ぐ | — |
| `--test-cases` / `--coverage`（任意 `--from-diff` / `--from-tla` / `--on` / `--law-module`） | **Law 駆動 QA テスト設計・仕様識別カバレッジ核** | 統一 Law から境界点（on/off-point）・同値分割・ガード通過／拒否・各 `invariant required` 単独違反の最小ネガティブケース・最小遷移列を Given/When/Then 形式（JSON＋`-H` Markdown 表）で導出し全ケースを通常 Evaluator で検算。`--coverage` は未分離・未観測ファイバーと最小追加テスト条件を特定。特定言語のテストコード生成には依存しない | 無界・未観測述語 → 仮に生成せず `omitted_cases` 記録または `undetermined` |

### 2.6 `diff`（影響範囲・変更後再検証・計算再利用）と `tla`（外部ハブ）

| コマンド | 自動選択バックエンド | 自動変換規則と計算内容・検算 |
| --- | --- | --- |
| `diff --impact [--changed PATH\|-] [--changed-diff PATH\|-]` | **統一 IR `DependencyGraph` + `revision`** | `archsig.lock` 照合、`--changed`（`-` による stdin 改行区切り含む）、または `--changed-diff`（Unified Diff の `+++ b/<path>`・`@@ -a,b +c,d @@` から行ハンク `path:L1-L2` を抽出）から行範囲重なりで影響 Law 宣言（`invalidation_cone`）を精密抽出し、スナップショット起点の不要な全個体波及を抑止しつつ未モデル化パス／アンカー外変更を `unmodeled_changed_path` として分類報告。`verify --from-diff <handle>`・`plan-obs --test-cases --from-diff <handle>` へ直結 |
| `diff <snap1> <snap2>` / `diff <snap1> --on <handle>#<idx>` | **統一 IR 比較 + `revision`（SNF 再利用）** | 差分スロット（未変更の継承 `Ref<T>` を誤報告しない）、全検証/求解のステータス遷移（改善・退行）、非空追記の単調保存、作用素不変時の SNF $UMV=D$ 再利用復元 |
| `tla export` / `tla ingest` | **TLA+ 双方向ハブ** | 統一 IR の `operation`（`match`/`let`/`rem`/`Option<T>`・複数エンティティ/複数主体・`--op`/`--state-constraint`/`--eventually`/`--fairness`・`--from-mapping`・最小実現 `--on`）から `.tla`/`.cfg`/`tla-mapping.json` を純粋 Rust で導出し、TLC 結果・全ステップ `trace_steps[]`・6 区分（活性違反・`TypeOK` 超過変数特定含む）・探索メトリクス 7 項目を `.archmap` 差分スナップショットとして還流 |

---

## 3. 判定不能（`undetermined`）の厳格規律

以下のいずれかに該当する場合、エンジンは決して近似や推測で `established` / `refuted` を返さず、必ず `verdict: "undetermined"`（exit `2`）と具体的な判定不能理由コードおよび `next_actions[]` を返す。

### 3.1 判定不能理由コード一覧（全 26 種）
1. `unobserved_dependency`: 未観測スロット（`missing`）または語長不足への依存。不足スロット一覧を必須添付。
2. `guarded_operation_requires_model_check`: 数値変数や無限型に依存するガード・制御分岐付き `operation` に対する `--all-words` 要求（`tla export` を案内；有限制御型のみで閉じる区分多項式系は単体決定可）。
3. `nonlinear_point_existence_out_of_scope`: `Q` / `Z` 上の一般非線形多項式に対する有理点／整数点存在判定（素数冪局所反証および Hensel–Newton 単純根持ち上げの対象外となる非線形系）。
4. `integer_inequality_out_of_scope`: 上下限のない無限 `Z` 線形不等式修復（有界整数差分不等式は対応済み）。
5. `rational_change_quantification`: 有理半空間核で展開不能な無限量化。
6. `infinite_presentation_not_finitely_reducible`: 有限還元できない無限表示。
7. `unsupported_coeff_ring`: 指定演算が非対応の係数環（例: 非体係数の `open_repair` / `triple_lift`、非単項 `Z` 補因子の `safe_scheme`）。
8. `quotient_ideal_out_of_scope`: `Z` 上のパラメトリック状態ルール商環イデアル所属判定（0 パラメータ `Z` 商環は Strong Gröbner 基底で厳密決定可）。
9. `open_condition_in_interaction`: 開条件 $D(g)$ が本質的に絡む相互作用解析。
10. `unbounded_search_out_of_scope`: 探索長（`max_steps` / `max_length` 等）未指定の無界探索。
11. `constructible_stratification_out_of_scope`: 構成可能像・層別の次元/構造適用外。
12. `finite_enumeration_out_of_scope`: 構造的に非有限な候補空間。
13. `universal_ring_out_of_scope`: 全係数安定性 $\mathcal{R}(R)$ の適用外。
14. `non_noetherian_infinite_presentation`: 非 Noetherian 無限表示による Artin 局所同型判定不能。
15. `square_zero_condition_violated`: 平方零拡大条件 $M^2 = 0$ の未充足。
16. `syzygy_out_of_scope`: 未検証 `Z` 族等の syzygy 適用外。
17. `artin_order_out_of_scope`: Artin 探索次数不足または線形前提未充足。
18. `diagnostics_stratification_out_of_scope`: 診断層層別の適用外（`Z` 基底等）。
19. `disconnected_graph_out_of_scope`: 非連結・非単純グラフ。
20. `unsupported_completion_class`: 有限表でもアフィンでもない補完クラス。
21. `operator_not_uniquely_determined`: 変更前後の作用素が一意に定まらない（`revision` 判定不能）。
22. `operator_revision_reuse_rejected`: 作用素の性質変更により SNF 分解の再利用条件を満たさない（`revision` 再利用拒否）。
23. `empty_interpretation_fiber`: 観測と整合する解釈分岐が 0 件（空ファイバー）。`proof_scope.vacuously_true_empty_fiber = true` を必ず併記する。
24. `visibility_insufficient`: `expose` 公開値が Law 判定を因子分解するのに不十分（`compose --visibility` を案内）。
25. `resource_limit_exceeded`: 50 項目の SHIGURE 計算上限超過（超過キー・上限値・観測値を添付）。
26. `applicability_condition_not_met`: その他の明示適用条件未充足（条件名と詳細を添付）。

### 3.2 5 つの混同禁止ルール
1. **未観測 ≠ 零 / 偽 / 空 / `none`**
2. **代数閉包上の幾何点存在 ≠ $\mathbb{Q}$ 点 / $\mathbb{Z}$ 点存在**
3. **非一意解（複数解あり）≠ 解なし（`refuted`）**（`solve` は `established`＋候補一覧を返す）
4. **空の候補空間（空ファイバー）≠ 全解釈成立**（`verdict: "undetermined"`, `empty_interpretation_fiber`, `proof_scope.vacuously_true_empty_fiber = true` を明示）
5. **モデル上の検算（`exact_algebraic_model`）≠ 実コード動作証明**（実コード適用後の `diff` とテストを区別）

---

## 4. SHIGURE 計算上限（50 項目）・協調中断・キャッシュの段階導入

### 4.1 SHIGURE 計算上限（50 項目）および IR 固定上限
既存の 50 項目上限（`max_buchberger_pairs = 4096`, `max_syzygy_pairs = 4096`, `max_bigint_bits = 16384`, `max_poly_terms = 16384`, `max_safe_scheme_word_length = 16`, `max_migration_vertices = 16`, `max_int_obs_dim = 32` 等）をすべて継承し、`archsig.workspace` の `limit KEY = N;` または CLI の `--limit KEY=N` で一元設定する。これとは別に、IR 構築・評価・多項式低下の安全弁として固定上限（`max_cech_simplices = 32_768`, `max_view_depth`, `max_eval_expr_depth`, `max_eval_steps`, `max_poly_lower_steps = 200_000`, `constraint_lowering_depth`）を設け、超過時は `undetermined`（`resource_limit_exceeded`）と `ask_human` 案内を返す。

### 4.2 協調中断（`Control`）
全バックエンドの反復ループ（Gröbner・syzygy・SNF・Chevalley・Artin・DP・hitting set 等）は `Control` を検査し、`SIGINT`（exit `130`）・`SIGTERM`（exit `143`）・`--timeout`（exit `124`）時に途中破綻させず、確定済みの結果を保持して安全に終了する。

### 4.3 決定論的キャッシュの段階導入境界
[Tooling 編集ガイドライン](../guideline.md) の先回り実装抑止原則に従い、`.archsig/cache/` のキャッシュは次の 2 段階に分けて導入する:
* **第 1 段（初期実装必須）**: 入力全体の正規 IR ダイジェスト・コマンド引数・計算上限・バックエンド版をキーとする **コマンド単位の決定論的内容アドレスキャッシュ**（`source_freshness` はキーに含めずヒット時に返却封筒・ストアへ最新値を反映し、ハンドル／証跡ファイル欠損・破損時は再計算へフォールバックする）、および `diff` における作用素不変 SNF 分解（$UMV=D$）再利用。
* **第 2 段（アリアドネ局所消去＋部分グラフ DAG キャッシュ）**: `.archsig/cache/subgraph/<hex>.json` に、各パッチおよび木分解合併ノードの正規化された IR 部分グラフ digest・計算上限・ソルバ版をキーとしてアリアドネ局所要約 $\mathcal I_i$ を決定論的に保存・再利用する（キャッシュ命中・失効統計は出力封筒・証跡 JSON へ一切混入しない）。再利用時も `--no-cache` 実行時と stdout・`evidence.json` が 1 バイトの差異もなく一致し、復元解は必ず元式全体の独立モデル再評価検算（`ReevalCheck`）を通過する。
