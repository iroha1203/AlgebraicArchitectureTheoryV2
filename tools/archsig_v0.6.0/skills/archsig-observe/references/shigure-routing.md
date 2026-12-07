# 目的別ルーティングと SHIGURE 運用

利用者は内部バックエンド名や専用記述形式を選ぶ必要はない。統一 DSL（7 プリミティブ＋`candidate`／`interpretation`／`trace`）に対して目的に応じた計算コマンド（6 種）を実行すると、コンパイラ層が統一 IR と型・構造から最適なバックエンド（有限・線形・整数 SNF・多項式・格子障害・最小実現など）を自動選択・検証する。

---

## 1. 利用目的別のコマンド対応表

| 利用目的 | コマンド・主要フラグ | 自動選択バックエンド | 主な出力とハンドル連鎖 |
| --- | --- | --- | --- |
| **1. ルール検査・値評価・未観測下部分評価** | `archsig verify [--snapshot S] [--target DECL] [--eval VIEW] [--bind P=@S/subj]` | `basic_eval` / `partial`（欠測時） | `established` / `refuted`（1-based `locations`）/ `undetermined`（`missing_slots`＋`plan-obs --from`） |
| **2. 全語安全性・閉部分不能証明** | `archsig verify --all-words [--entity E] [--param-val K=V] [--dual-probe]` / `verify --closed-scope --expose ... --change ...` | `safe_scheme` / `open_repair` | 安定語長 $m_0$・最大安全スキーム・双対汎関数による外部非依存修復不能証明。ガード付き操作時は `tla export` を案内 |
| **3. 修復案・最小範囲・最適化・障害診断・将来要求** | `archsig solve --change DECL [--diagnose] [--optimize scope,cost] [--future-req DECL --req-dir ... --compare-law ...] [--rational-relax]` | `finite_repair` / `snf` / `rational_halfspace` / `shigure_solve`＋`preservation` / `interaction`＋`integer_obstruction`＋`lift`＋`artin` / `repair_obs` / `multi_lift` | 複数候補（`h#0, h#1, ...` → `verify --on h#0` 検証可）、解なし時 `empty_witness`＋素数冪障害・極小不整合制約、パレート前線 |
| **4. 複数情報源トリアージ・別名文脈同値性** | `archsig triage [--snapshot S] [--target DECL]` / `triage --aliases --correspondence ... [--expose ...] [--context-closed]` | `multisource` / `occurrence` | 高次矛盾 MUS・最小根拠集合・優先度付き `findings[]`（1-based `locations`）・別名同値類と最小補助属性分離数 |
| **5. 分担統合・PR 合流・公開境界・内部置換・段階移行・解像度比較** | `archsig compose --assemble\|--merge\|--visibility\|--internal-replace\|--migrate\|--compare-reading ...` | `assemble`＋`assemble_map` / `diagram` / `multi_lift`（3 本 PR・非可換重なり）/ `visibility` / `open_repair` / `path`＋`transfer`＋`migration_plan`＋`tree_groupoid` / `diagnostics`＋`atlas`＋`integer_obstruction` | 統合モデル・合流パラメータ復元・最小追加公開集合・境界固定内部置換反例・最適段階移行経路・比較写像の調和下界 |
| **6. 最小確認箇所・複数解釈・最小線形実現・差分比較** | `archsig plan-obs --from H \| --interpretation ID [--adaptive] \| --from-trace ID [--max-state-dim N] [--compare ...] [--check-minimality] \| --check-fibers` / `archsig diff --impact \| <s1> <s2>` | `needed`＋`observe` / `robustness`＋`chevalley`＋`observations` / `hankel_realization` / `check_fibers` / `revision` | 不足スロット・4 領域分類・適応的決定木・最小線形実現モデルと最短分離語・精密影響範囲・SNF 再利用比較 |

---

## 2. 係数域・型厳守・判定不能（`undetermined`）の解釈規律

1. **`Z` と `Q` を暗黙混同しない**: 整数型 `Z` の修復問題では整数解だけを探す（有理数上では可解で整数上では不成立の場合も、無断で有理解へ丸めず `refuted` と有限素数冪障害 `mod p^a` を返す。有理緩和との比較が必要なときだけ `--rational-relax` を明示する）。
2. **未観測（`missing`）を `0` や `false` にしない**: 欠測により判定が決まらない場合は `undetermined`（exit `2`）と `missing_slots[]` を返す。`partial` は三値論理で真偽が決まる範囲だけを確定し、残りを未決として報告する。
3. **複数解と解なしの区別**: 2 個以上の有効解がある `solve` は `established`（exit `0`）＋複数候補（`#0`, `#1`, ...）を返し、`refuted` にしない。解が 0 個の場合だけ `refuted`（exit `1`）と `empty_witness` を返す。
4. **空ファイバー（整合分岐 0 件）の形式成立禁止**: `plan-obs --interpretation` で観測と整合する分岐が 0 件の場合、全解釈成立（`established`）と誤認せず、必ず `verdict: "undetermined"`・`empty_interpretation_fiber`・`proof_scope.vacuously_true_empty_fiber: true` を返す。
5. **モデル検算と実コード検証の分離**: `proof_scope.scope_kind = "exact_algebraic_model"` は数学モデル上での独立再評価検算を示す。実コードへの反映後は必ず新スナップショットを `record` し、`archsig diff` とテストで実動作を確認する。

---

## 3. リソース上限の調整方針

`resource_limit_exceeded`（exit `2`）が出た場合、`next_actions[]` に超過したキー名・上限値・観測値が返る。闇雲に巨大化する前に問題分割やスコープ限定を確認し、妥当な範囲で `--limit KEY=N`（または `archsig.workspace` 内の `limit KEY = N;`）を指定する。並列計算を高速化する場合は `--jobs N` を用いる（出力と `evidence.json` は `--jobs 1` とバイト単位で同一）。
