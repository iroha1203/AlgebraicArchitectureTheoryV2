# 既存静的解析ツールとの連携・競合トリアージ手順

## 1. 静的解析ツールと LLM 読解の役割分担

対象言語（Rust / Go / TypeScript / Python / Java / C# 等）の既存解析ツール（型チェッカ・Linter・コンパイラ等）を**実際に実行できた**場合と、AI エージェントが直接ソースを読解する場合で、`Origin` の取得手段を厳密に区別する。

| 情報源 | `Origin.mode` | `Origin.kind`（`via`） | ルール |
| --- | --- | --- | --- |
| 実ツール（型検査・AST・定数解析）の機械確定出力 | `observed` | `static_analysis` | 実際にツールを実行した事実だけを記録する |
| テスト・トレース等からの実行時観測 | `proposed` | `runtime_observation` | 実装コード確定値（`observed`）へ直接混ぜない |
| AI エージェントによるコード直接読解・仮説 | `observed` / `proposed` | `llm_candidate` | 未確認の対立解釈は `--candidate`＋`--mode proposed` で記録する |
| 人間が仕様文書または確認結果として承認確定 | `specification` / `observed` | `human_adopted` | 人間の明示確認なしに付与しない |

- 静的解析ツールを使えない環境でも、ArchSig 単体＋`via llm_candidate` 読解だけで全ワークフローを完結できる。ツール未実行のまま `--via static_analysis` を付けることは厳禁。

---

## 2. 結論注入の事前防止

解析ツールや LLM の出力を取り込む際、以下のような診断結論・判定語・計算出力を `.atoms` や `.archmap` の識別子へ含めてはならない（`conclusion_injection` exit `65`）。

- 禁止語例: `is_violation`, `has_mismatch`, `is_repairable`, `residual_ideal`, `empty_witness`, `obstruction`, `syzygy`, `cohomology`, `cech_defect`, `invalidation_cone`, `minimal_conflict_sets`, `minimal_supports`, `law_holds`, `verdict`, `proof_scope`。
- 既存の判定フラグをコードから読んだ場合も、結論フラグそのものではなく「条件を構成する生の入力状態・設定値・制約対象パラメータ」を Atom として定義する。

---

## 3. 競合候補の記録とトリアージ実行（`record --candidate` → `triage`）

静的解析ツールと LLM 読解（または仕様書）が同一スロットについて異なる値を示した場合、黙って上書きせず `archsig record --candidate` で両者を保持し、`archsig triage` で確認優先度を計算する。

確認コストを変える場合は、`.archmap` ではなく Law 側（`expose` / `change` / `view`）の `observe_cost` で設定する（未指定時は一律 `1`）。

```sh
# 1. 競合する LLM 読解候補を追記
archsig record --map maps/cfg.archmap --snapshot v1 \
  --candidate --origin o_llm --mode proposed --via llm_candidate \
  --at src/cfg.rs:2-2 --note "ラッパー関数側の上限解釈" \
  --set o1.discount=10

# 2. 複数情報源の競合トリアージを実行（-H で人間確認向け表示も可）
archsig triage --snapshot v1
```

出力には以下が構造化される:
- **`verdict: "refuted"`（exit `1`）**: 情報源どうしの直接矛盾または対象ルールとの不整合を検出（全候補整合時は `verdict: "established"`、exit `0`）。
- **`findings[]`**: 極小衝突集合（MUS）と確認優先度（`high_llm_candidate` → `medium_conflict` → `low_unverified`）、および `--root` 有効時の 1-based 実ファイル行範囲（`locations[]`）。
- **`candidates[]`**: 対象ルールを満たすために採用し得る最小根拠セット（`minimal_support`）と最小確認費用候補。
- **`next_actions[]`**: 確認関門 `confirm_observation` への案内。

---

## 4. 人間確認後の確定記録と改善検証（`diff v1 v2`）

人間が該当行（特に `high_llm_candidate`）を確認して正しい値を採用したら、旧候補を削除するか、新スナップショット `v2 extends v1` で確定値を記録する。`v2 extends v1` で対象フィールドに `update` を記録すると、継承されていた未確認候補は自動的に解消される。

```sh
# 不要な誤候補を取り消す場合
archsig record --map maps/cfg.archmap --snapshot v1 --origin o_sa --remove candidate o1.discount

# 新スナップショットで確定値を記録し、変更前後を比較
archsig record --map maps/cfg.archmap --snapshot v2 --extends v1 --origin o_sa --set o1.discount=10
archsig diff v1 v2 --target CfgRules.balance_ok
```
