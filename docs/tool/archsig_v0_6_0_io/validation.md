# 適合基準（全 9 ユースケース・負例・自己モデル）

本書は、ArchSig v0.6.x（現行 v0.6.1、仕様識別子 `archsig/0.6.0`）の I/O 仕様に対する実装の適合性を判定する **必須テストシナリオ（全 9 実践ユースケース＋必須負例＋非機能要件＋自己モデル）** を定める。
実装は本書に定める全項目を、統一 DSL 入力・自動ロック・統一出力封筒（`archsig.response/1`）のみで通過しなければならない。

---

## 1. 全 9 実践ユースケースの適合基準

| # | シナリオ | 必須入力（統一 DSL のみ） | 必須コマンド列と期待される検証結果 |
| --- | --- | --- | --- |
| **1** | **基本ルールチェック**（公開 API 認証・層依存） | `.atoms` + `invariant required` + `.archmap` | `archsig record`（`archsig.lock` 自動生成）→ `archsig verify`: 適合対象は `established`（exit `0`）、違反対象は `refuted`（exit `1`）で `findings[0].locations` に 1-based 行範囲が付くこと。前提 `when` 不成立行は `not_applicable` と区別すること |
| **2** | **段階検知・部分評価・全語安全・閉部分不能証明** | 欠測（`missing`）付き `.archmap` + `invariant` + 無ガード多項式 `operation` + 複数 `expose` + `change` | (a) `verify` が `undetermined`（`unobserved_dependency`）＋ `next_actions: [plan-obs]` を返し、`plan-obs --from <h>` が不足スロットを特定すること。(b) 既存観測どうしの矛盾は `partial` バックエンドで MUS を抽出すること。(c) `verify --all-words` が安定語長 $m_0$ と最大安全スキーム（または最短反例語）を返すこと。(d) `verify --closed-scope --expose ... --change ...` が双対汎関数による外部非依存の修復不能証拠を返すこと |
| **3** | **変更前の修復案探索・パレート・将来要求耐性** | `change`（`fix` / `allow` 個別費用 / `observe_cost` / `goal`）+ `invariant`（将来要求引数含む） | (a) `solve` が有限／整数 SNF／有理半空間／多項式 Gröbner を自動選択し、複数解は `established`＋候補ハンドル `h#0, h#1, ...`、解なしは `refuted`＋解なしの検算証拠（`empty_witness`）＋`interaction`（極小不成立制約群）を返すこと。(b) `verify --on h#0` で候補上の元 Law 成立を独立再検証できること。(c) `solve --optimize` がパレート前線を、`solve --future-req`（および `--compare-law`）が 1 次持ち上げ障害と滑らかチャートを返すこと |
| **4** | **鮮度確認・影響範囲・変更後再検証・内部置換** | `archsig.lock` + 実ファイル変更 + `snapshot v2 extends v1` + `expose` + 置換前後 Law | (a) 実ファイルを 1 バイト変更または行移動した状態で `status` が `stale_content` / `line_shifted`（exit `1`）を検知し、`archsig lock` / `record` が既存アンカーの陳腐化を無断上書きしないこと（行移動は `lock --relocate` で追従）。(b) `diff --impact` が統一 IR 依存グラフから精密な影響範囲（無関係宣言を fail-closed で巻き込まない）を返すこと。(c) `diff v1 v2` が差分スロット・改善/退行遷移・SNF 再利用結果を返すこと（`-H` でも漏れなく表示されること）。(d) `compose --internal-replace --expose ... --before-law ... --after-law ...` が共有関係一致・境界固定反例を検証すること |
| **5** | **静的解析＋LLM＋仕様の競合トリアージ** | `static_analysis` 確定事実 + `llm_candidate` / `specification` の `candidate` + Law `observe_cost` | `record --candidate` → `triage`: 2 源整合・3 源高次矛盾の MUS、最小根拠セット、優先度（`high_llm_candidate` 最優先）と 1-based 行範囲付き `findings[]` を返すこと。人間確認後に `v2 extends v1` で `update` 確定すると継承候補が自動解消され、`diff v1 v2` が `refuted -> established` を示すこと |
| **6** | **分担統合・複数 PR 合流・可視性補完・段階移行** | 複数担当 Snapshot + `correspondence`（`map` / `lift` / `symmetry`）+ 複数 `expose`（`optional_reads`）+ `change`×3 + `migration`（`bridge` / `phase` / `step`） | (a) `compose --assemble` で 3 担当以上を含む担当別モデルから全体モデルを組立て全体 Law を検査できること。(b) `compose --merge` で 2 本 PR 合流（可換残差・復元）および 3 本以上 PR の三重持ち上げ障害／3 パッチ以上の非可換重なり補正が自動動作すること。(c) `compose --visibility` で偽一致反例と包含極小・費用最小の追加公開セットを返すこと。(d) `compose --migrate --correspondence ... --max-steps N` で同時変更幅・最小橋・状態グラフ・自動木分解最適経路・有効状態多段移送を返すこと |
| **7** | **多言語・マイクロサービス横断整合・別名解析** | 共通 `.atoms` + Go/TS/Rust アンカー混在 `.archmap`（`candidate alias` 含む）+ `correspondence` | 言語名・拡張子に依存せず `verify` / `compose` が同一計算を行うこと。`triage --aliases` が使用文脈に基づく同値類と最小補助属性分離数を返すこと |
| **8** | **TLA+（TLC）双方向連携** | ガード付き `operation` + `invariant` + `.archmap` | (a) ガード付き操作へ `verify --all-words` を実行すると `guarded_operation_requires_model_check`（exit `2`）＋ `next_actions: [tla export]` を返すこと。(b) `tla export --law-module ... --bound ... [--param ...]` で `.tla`/`.cfg`/`tla-mapping.json` を生成し、`tla ingest --record-entity ...` で TLC ログの反例最終状態と探索メトリクス 7 項目を `.archmap` 差分スナップショット（`proposed`）へ還流できること。(c) 有限境界通過時に `proof_scope.bounded = true` となり無条件証明と混同しないこと |
| **9** | **曖昧レガシーの最小確認箇所・最小線形実現・整数障害** | `interpretation`（離散・多項式制約分岐）+ `trace`（`observing` 型付き）+ `Z` 型 `change` | (a) `plan-obs --interpretation --change ...` が頑健性 3 量化・4 領域分類・全包含極小観測集合・`--adaptive` 適応的決定木を返すこと。(b) `plan-obs --from-trace <id> --max-state-dim N` が入出力トレースから最小線形実現を復元し、`--compare` で有界長同型または最短分離語を返すこと。(c) `Z` 型 `solve` で有理可解・整数不可解な問題に対し、有限素数冪 `mod p^a` 非可解証拠と SNF 合意・離散 Hodge–Laplacian 調和下界を返すこと |

---

## 2. 必須負例（必ず拒否または `undetermined` とすべきケース）

| # | 負例カテゴリ | 入力・操作 | 必須結果 |
| --- | --- | --- | --- |
| N-1 | **JSON 入力の拒否** | `.atoms.json` や JSON 構文ファイルを `--schema` / `--map` / `--law` へ渡す | 構文エラー（exit `65`）。JSON フォールバックを行わない |
| N-2 | **旧 `shigure ...` 専用 DSL の拒否** | `.law` に `shigure task` や `complex { diff 1 = ... }` を書く | 構文エラー（exit `65`）。7 プリミティブ以外の構文を受理しない |
| N-3 | **結論注入の拒否** | `.atoms` / `.archmap` の任意の宣言・コンストラクタ・フィールド名に `is_violation`, `IsViolation`, `obstruction`, `residual_ideal` 等を使う、または `.law` で `fix` 済みフィールドを `allow` 変更対象にする | `conclusion_injection` エラー（exit `65`） |
| N-4 | **浮動小数点・不正リテラル** | `1.5`, `-0`, `-0/2`, `1/0`, `2 mod 4`（合成数法） | 字句／型エラー（exit `65`） |
| N-5 | **由来 `mode` 逆流混在** | `observed` スナップショットの確定 `subject` に `proposed` 由来を付ける、または `observed` スナップショットが `proposed` を `extends` する（`candidate` 外） | 静的検査エラー（exit `65`）。なお `proposed` が `observed` を `extends` すること（TLA+ 還流等）は許可 |
| N-6 | **欠測の誤補完禁止** | `missing`（または省略）のフィールドを `0` / `false` / `none` / `[]` として評価しない | `verdict: "undetermined"`（exit `2`, `unobserved_dependency`）＋ `missing_slots` 明記 |
| N-7 | **`--locked` 鮮度ずれ・無断上書き防止** | 実ファイルを 1 バイト書き換えて `verify --locked` を実行、または行移動後に `archsig lock` を実行 | `--locked` は `lock_stale` エラー（exit `65`）、既定 `archsig lock` は exit `1`（`refuted`）。いずれも `archsig.lock` を無断上書きしない |
| N-8 | **非線形 $\mathbb{Q}/\mathbb{Z}$ 点存在** | $x^2 + 1 = 0$ のような非線形多項式に対する `Q` / `Z` 解探索 | `verdict: "undetermined"`（exit `2`, `nonlinear_point_existence_out_of_scope`） |
| N-9 | **無界探索** | `migration` に `max_steps` も `--max-steps` も指定しない探索（または `lift_word` に上限なし） | `verdict: "undetermined"`（exit `2`, `unbounded_search_out_of_scope`）＋ `--max-steps` の `next_actions` |
| N-10 | **リソース上限超過** | `--limit max_buchberger_pairs=1` 等で意図的に上限超過させる | `verdict: "undetermined"`（exit `2`, `resource_limit_exceeded`）＋超過キーと観測値 |
| N-11 | **非一意解と解なしの区別** | 2 つ以上の解がある `solve` | `verdict: "established"`（exit `0`）＋ `candidates` 2 件以上（`refuted` にしない） |
| N-12 | **空ファイバーの形式だけの成立防止** | 観測と整合する解釈が 0 件の `interpretation` | `verdict: "undetermined"`（exit `2`, `empty_interpretation_fiber`）＋ `proof_scope.vacuously_true_empty_fiber = true` を明示し、全解釈成立と誤認させない |

---

## 3. 非機能・決定論性・自己モデルの適合基準

1. **フォーマッタ冪等性**: すべての適合例の入力ファイルに対して `archsig fmt` を 2 回適用した結果がバイト一致し、`archsig fmt --check` が exit `0` を返すこと。
2. **並列決定論性**: 同一入力に対する `--jobs 1` と `--jobs 4` の stdout JSON（`archsig.response/1`）と `evidence.json` がバイト単位で完全一致すること。
3. **キャッシュ等価性**: キャッシュあり実行（第 1 段コマンド単位キャッシュおよび SNF 再利用、ならびに第 2 段導入後の部分グラフキャッシュ）と `--no-cache` 実行の出力がバイト単位で完全一致すること。
4. **協調中断安全性**: `--timeout`・`SIGINT`・`SIGTERM` 中断時に破損ファイルや一時ゴミを残さず、対応終了コード（`124`/`130`/`143`）と `interrupt_kind` で終了すること。
5. **表現不変性**: ID 名・ファイル分割・コメント・ソースパスを変更しても、数学的に同型な対象に対する判定と解集合の構造が一致すること。
6. **自己モデル適合**: ArchSig 自身のアーキテクチャ規律・三層分離・16 コマンド上限・疎結合境界を `tools/archsig/self_model/`（`.atoms` / `.law` / `.archmap` / `archsig.lock`）で原始観測事実と実コードアンカーにより表現し、ビルド済みバイナリ自身で `fmt --check`・`lock --check`・`verify --no-cache`・`diff --impact`・`plan-obs --test-cases` が成立することを確認する（自己検査の成功を入力事実へ再投入する循環・結論注入は禁止）。
7. **v0.6.1 拡張適合（増分再検証・QA テスト設計・最小線形実現・再構成・TLA+ 6 区分）**: `verify --from-diff` は全件 `verify` と結果同値であり前提不一致時は fail-closed（exit `65`）すること、`plan-obs --test-cases` の全出力ケースが通常 Evaluator で期待判定と一致すること、`record --on <handle>#<idx>` が元の `observed` 由来を汚染しないこと、`tla ingest` が 6 区分（活性違反 `liveness_violated` および `TypeOK` 超過変数特定を含む）を厳密分離することを確認する。
