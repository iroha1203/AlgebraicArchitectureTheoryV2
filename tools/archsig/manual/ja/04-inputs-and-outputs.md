# 第 4 章: 入出力の仕組みと読み方

[← 第 3 章: 同梱 SKILL](03-bundled-skill.md) | [目次へ戻る](README.md) | [第 5 章: 実践利用ケース集へ進む →](05-use-cases.md)

## 1. 入力ファイルの 5 種別（統一 DSL ＋自動ロック）

| ファイル | 記述内容 | 管理主体 |
| --- | --- | --- |
| `archsig.workspace` | `root`, `schemas`, `laws`, `maps`, `default_snapshot`, `limit` 設定 | 人間 / AI（`init` 生成可） |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align`（各項目の説明文が必須） | ユーザー / AI |
| `*.law` | `law`: 7 プリミティブ（`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`） | ユーザー / AI |
| `*.archmap` | `origin`, `snapshot`（`subject`/`update`/`remove`/`complete`/`candidate`）, `interpretation`, `trace` | AI（`record`）/ ユーザー |
| `archsig.lock` | スキーマの正規ハッシュ、実ファイル SHA-256、`byte_span`、`excerpt_digest` | **CLI 自動管理のみ** |

- **JSON 入力・手動ハッシュ不要**: `.atoms.json` / `.archmap.json` のような JSON 入力は syntax error（exit `65`）として拒否されます。`.archmap` には `origin` または各事実（`subject` / `update` / フィールド代入 / `candidate` / `branch` / `trace`）に `@ "rel/path:L1-L2"` だけを書きます。`archsig record` で明示 `--at` を指定して再観測したアンカーは `archsig.lock` へ自動同期されます（他の未確認アンカーの鮮度不一致は上書きせず保持します）。
- **厳密数値**: `Z`（任意精度整数）、`Q`（厳密有理数 `3/2`。整数リテラルも `Q` 文脈では有理数扱い）、`Fp(p)`（素数 `p` を法とする剰余数、例: `2 mod 7`）を使用します。浮動小数点 `1.5`・`-0`・`1/0`・素数以外の法はすべて exit `65` で拒否されます。
- **結論注入の型レベル禁止**: `is_violation`, `has_mismatch`, `verdict`, `residual_ideal`, `obstruction` 等の結論・診断識別子を `.atoms` / `.archmap` へ入れること（一方で `is_valid` 等は業務状態名として許容）、および `fix` 指定フィールドを `allow` で変更対象にすることは `conclusion_injection`（exit `65`）で拒否されます。
- **同一スナップショットの重複代入・上書き保護**: 同一 `subject` / `update` ブロック内の同一フィールド重複代入（`duplicate_field_assignment`）および、同一スナップショット内で `static_analysis` / `human_adopted` 確定スロットへ `llm_candidate` が異なる値を直接上書きする操作（`cross_origin_overwrite_blocked`）は exit `65` で自動拒否されます。複数ソース間の食い違いは `--candidate`（有限 enum・有限 `Text` 候補を含む）で分離記録して `archsig triage`（複数観測者間は `triage --compare`）で優先順位を付け、人間確認後は `record --adopt` で `observed via human_adopted` へ昇格します。

### 統一 DSL クイックリファレンス

- **スキーマの型（`*.atoms`）**: スカラ型（`Bool`, `Z`, `Q`, `Fp(p)`, `Text`）、代数的データ型（`data`）、コンテナ型（`Option<T>`, `Set<T>`, `Map<K, V>`, タプル）、構造参照（`Ref<E>`, `Owned<E, self>`）、有向辺（`arrow`）。
- **Law の 7 プリミティブ（`*.law`）**:

| プリミティブ | 役割 |
| --- | --- |
| `view` | 純粋な派生式（`match`・`forall`・`exists`・算術・参照の補助定義） |
| `expose` | モジュール間や内部置換で固定・共有する公開境界（観測インターフェース） |
| `invariant` | 観測データが満たすべき設計ルール（必須 `required` / 任意 `optional`、`when` 前提ガード可。`optional` は `verify --include-optional` で非ブロッキング警告として併記監査） |
| `operation` | 状態遷移（無ガードまたは `when` ガード付き。`--all-words` や `tla export` で使用） |
| `change` | 許容変更空間（固定する `fix`、変更を許す `allow ... [cost C]`、任意の `goal` / `invertible`） |
| `correspondence` | スキーマ間・サービス間・改訂前後の対応関係 |
| `migration` | 段階移行仕様（フェーズ・ステップ上限・遷移ガード） |

- **`archsig.lock` の 4 つの鮮度状態**:

| 状態 | 意味 | 安全な回復手順 |
| --- | --- | --- |
| `fresh` | ロック済みスキーマと抜粋が実ファイルと完全一致 | 対応不要 |
| `line_shifted` | 同一ファイル内で抜粋内容が一致したまま行位置だけが一意に移動 | `archsig lock --relocate` で自動追従 |
| `stale_content` | アンカー行の実ファイル内容が変化 | 対象行を確認し、仕様・値変化なら明示 `--at` 付きで `v2 extends v1` を記録（該当アンカーのロックも自動同期）、意味不変を確認できた箇所のみ `archsig lock --rehash --anchor "path:L1-L2"` |
| `missing_file` | アンカー先のファイルが存在しない | 移動・削除後の構成を新しいスナップショットへ再観測 |

## 2. 統一レスポンス形式（`archsig.response/1`）

すべてのコマンドは成功・反証・判定不能・中断・エラーを問わず、標準出力へ 1 行の正規 JSON レスポンス（`archsig.response/1`）を返します（`-H` / `--human` または `--format pretty` で可読表示に切り替えられます）。

主なトップレベル欄:
- `format` (`"archsig.response/1"`), `semantics` (`"archsig/0.6.0"`), `command`
- `verdict`（`"established"`, `"refuted"`, `"undetermined"`, `"usage"`, `"invalid"`, `"unsupported"`, `"error"`, `"interrupted"`）, `exit_code`, `interrupt_kind`
- `handle`: `.archsig/store/<handle>.json` に保存された結果ハンドル（非計算コマンドや開始前エラーでは `null`、`show` と `explain` は参照元の `handle`/`evidence_ref`/`proof_scope` を保持）
- `summary`: 1 行要約文
- `findings[]`: `id`, `kind`（11 種）, `severity`, `code`, `title`, `detail`（種別ごとの厳格な `Object` スキーマを強制検証）, `locations[]`（1-based 行範囲・`origin_id`・`origin_mode`・`origin_kind`）
- `candidates[]`: 複数候補・最小根拠・移行ステップ等（`<handle>#0`, `<handle>#1` で次段参照可能）
- `missing_slots[]`: 欠測スロット一覧（`snapshot`, `subject`, `field`, `field_type`, `suggested_locations`）
- `next_actions[]`: 次の一手（`run_command` / `record_observation` / `run_tla` / `adjust_limit` / `ask_human`）
- `proof_scope`: `scope_kind`, `backends_used`, `source_freshness`, `applicability_satisfied`, `bounded`, `vacuously_true_empty_fiber`, `reevaluation_verified`, `caveat`
- `evidence_ref`: 監査証跡ファイルパス（`.archsig/evidence/<handle>.json`、または `--full-evidence` で stdout 展開）
- `issues[]`: 構文・型・引数などの入力エラー詳細

## 3. 終了コード一覧（全 10 種）

| 終了コード | `verdict` | 意味 |
| ---: | --- | --- |
| `0` | `established` | 成立・成功 |
| `1` | `refuted` | ルール違反・競合・解なし・鮮度不一致・書式差分検出 |
| `2` | `undetermined` | 未観測依存・空ファイバー・適用条件外・計算上限超過 |
| `64` | `usage` | 引数／フラグ構文不正、分岐 DAG での既定スナップショット曖昧 |
| `65` | `invalid` | DSL 構文・型・参照・結論注入エラー、`--locked` 鮮度不一致 |
| `69` | `unsupported` | TLA+ 変換非対応型などの機能対象外 |
| `70` | `error` | I/O 失敗・排他ロック競合・内部エラー |
| `124` | `interrupted` | `--timeout` 超過（`interrupt_kind: "timeout"`） |
| `130` | `interrupted` | `SIGINT` 中断（`interrupt_kind: "SIGINT"`） |
| `143` | `interrupted` | `SIGTERM` 中断（`interrupt_kind: "SIGTERM"`） |

## 4. 人間向け整形出力（`-H` / `--human`）と監査証跡（`evidence.json`）

`archsig explain <handle> -H` は判定根拠を `Observed Facts & Sources` / `Applicability Checks` / `Backends & Evidence Summary` / `Re-evaluation & Verification` の 4 セクションで整形表示します。その他のコマンドも含め、`-H` / `--human` は共通フォーマッタで以下を出力します:

```text
[REFUTED] solve (h_sol_9f2a4c) — exit 1
Summary: ...
Findings (1):
  1. [blocking] ... (code)
     at path/to/file.rs:42-58 [observed / static_analysis]
Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[relax_constraints, expand_change_scope]
    ...

Scope: exact_algebraic_model | backends=[snf, integer_obstruction] | freshness=fresh | bounded=false | verified=true
Evidence: .archsig/evidence/h_sol_9f2a4c.json (inspect via `archsig show h_sol_9f2a4c --evidence`)
```

詳細な計算根拠（代数的証明データ・最小衝突セット MUS・元ルールでの独立再検算ログなど）は標準出力を抑えるため `.archsig/evidence/<handle>.json`（または `--out DIR/evidence.json`）へ分離され、`archsig show <handle> --evidence` や `--full-evidence` でいつでも全量を確認できます。
