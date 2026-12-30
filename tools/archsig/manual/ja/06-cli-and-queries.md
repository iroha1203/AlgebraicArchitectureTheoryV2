# 第 6 章: CLI コマンドリファレンス（全 16 コマンド）

[← 第 5 章: 実践利用ケース集](05-use-cases.md) | [目次へ戻る](README.md) | [第 7 章: トラブルシューティングへ進む →](07-troubleshooting.md)

## 1. 全 16 コマンド一覧

すべてのコマンドは `--flag value` と `--flag=value` の両形式を受理します。詳細は `archsig help <COMMAND>` または `archsig <COMMAND> --help`（`-h`。`archsig tla export --help` / `archsig tla ingest --help` を含む）で確認できます。選択されたモードと両立しないオプションは黙殺されず、終了コード `64`（`conflicting_flags`）で明示的に拒否されます。

| カテゴリ | コマンド | 用途と構文 |
| --- | --- | --- |
| 準備・保守 | `init` | 新規ワークスペース生成: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL 正規フォーマット・検査: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | ロック更新・検査・安全追従・明示再ハッシュ: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | `.archmap` と明示的 `--at` 再観測アンカーの `archsig.lock` 排他型安全同期（`static_analysis`/`human_adopted` 確定事実への異値 `llm_candidate` 上書きは exit `65` で拒否し `--candidate` を案内。`--batch`・`--on`・`--adopt` 対応）: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|-> \| --on HANDLE[#IDX] --snapshot ID \| --adopt TRIAGE_HANDLE[#IDX] --snapshot ID)` |
| 準備・保守 | `status` | 入力一括静的検査・全宣言一覧・欠測一覧・鮮度照合: `archsig status [--freshness]` |
| 中核計算 | `verify` | 設計ルール検証（既定 1 invariant あたり上限 50 件まで違反列挙、`--include-optional` で `optional` 非ブロッキング警告併記）・式評価・未観測あり段階検証・増分再検証・連続操作の安全性・局所修正可否判定: `archsig verify [--snapshot S] [--law-module M] [--target DECL]... [--max-violations N \| --all-violations] [--include-optional] [--eval V \| --on H \| --from-diff H [--baseline H] \| --all-words [--op OP]... \| --closed-scope]` |
| 中核計算 | `solve` | 修正案探索（複数違反個体の自動独立修復 `--each-violating`・最小実デルタ優先順位付け対応）・構造再利用（`--from`＋任意の `--allow-scope`/`--freeze`/`--change`/`--req-dir`）・最小変更範囲・コスト最適化・不成立診断・将来要求比較・却下理由照会: `archsig solve (--change DECL \| --from HANDLE [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL] [--req-dir P=V]...) [--snapshot S \| --on H] [--law-module M] [--each-violating] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| 中核計算 | `compose` | チームモデル統合・並行 PR 合流（`--law-module MOD` 絞り込み対応）・公開 API の不足検出・内部差し替え検証・段階移行・仕様と実装の粒度比較: `archsig compose (--assemble \| --merge ... [--law-module MOD] \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| 中核計算 | `triage` | 複数情報源の食い違い優先順位付け（有限 enum・有限 `Text` 含む）・複数観測者比較（`--compare`）・ID 別名の同一性チェック: `archsig triage ([--snapshot S] \| --compare S1 S2... \| --aliases ...) [--law-module M] [--target DECL]...` |
| 中核計算 | `plan-obs` | 不足観測・目標粒度別比較・適応絞り込み・トレースからの最小実現復元/予測・操作グラフ決定性診断・Law 駆動 QA テスト設計＆カバレッジ診断: `archsig plan-obs (--from H \| --interpretation ID [--goal G] [--observe K=V]... [--adaptive] \| --from-trace ID [--predict W]... \| --op-graph [--snapshot S] [--expose E]... [--law-module M] \| --check-fibers \| --test-cases [--from-diff H \| --from-tla H \| --on H] \| --coverage)` |
| 中核計算 | `diff` | 影響範囲算出（`--changed -` パス・`--changed-diff -` Unified Diff ハンク行粒度・未モデル化パス分類対応）・スナップショット／候補間比較: `archsig diff (--impact [--changed PATH\|-] [--changed-diff PATH\|-] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドル・候補割当て・`evidence.json` 抽出: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `explain` | 判定根拠（観測事実・適用範囲・英語統一されたバックエンド/証明証跡・`ir_sync`＋`drifted` 再実行案内）のオフライン照会: `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]`（`-H` で 4 セクション表示） |
| 照会・連携 | `tla` (`export` / `ingest`) | TLA+/`.cfg`/`tla-mapping.json` 導出（`--from-mapping`・複数主体・`--op`/`--state-constraint`/`--eventually`/`--fairness`）と TLC ログ還流（6 区分＋タイムライン）: `archsig tla export ...` / `archsig tla ingest ...` |
| 情報 | `version` | バイナリ版数（例: `0.6.1`）・出力形式・仕様識別子（`archsig/0.6.0`）返却: `archsig version` |
| 情報 | `help` | コマンド一覧と共通フラグ返却: `archsig help [COMMAND]` |

---

## 2. 共通グローバルフラグ

| フラグ | 説明 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` パス明示 | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードルートの上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイル（反復・CSV 可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイル（反復・CSV 可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイル（反復・CSV 可） | `workspace.maps` |
| `--locked` | `archsig.lock` 書換禁止・鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイル鮮度照合省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | コマンド単位キャッシュを使用せず全再計算 | 無効 |
| `-H`, `--human` | 人間向け整形出力（`--format human` と同義） | `json` |
| `--format json\|pretty\|human` | 標準出力形式（既定 1 行正規 JSON） | `json` |
| `--full-evidence` | `evidence.json` 全量を標準出力へ展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限上書き（反復可） | `workspace` / 既定値 |
| `--timeout DURATION` | 協調タイムアウト（`500ms`, `30s`, `2m`, `1h`）→ exit `124` | 無制限 |
| `--jobs N` | 決定論的並列ワーカー数（`--jobs 1` とバイト同一） | `1` |
| `--max-file-bytes N` | 読込ファイル最大サイズ（バイト） | `67108864`（64 MiB） |
| `--out DIR` | 出力ディレクトリ（`response.json`, `evidence.json`, TLA+） | `.archsig/` のみ |
| `--overwrite` | 既存 `--out DIR` 上書き許可（symlink は常に拒否） | 無効 |
| `--create-parents` | `--out DIR` 等の不足親ディレクトリ作成 | 無効 |
| `--no-fsync` | 保存時 `fsync` 省略（高速テスト用） | 無効 |
| `--verbose` / `--progress` | 進捗とバックエンド情報を stderr へ出力 | 無効 |

---

## 3. 利用目的別の自動バックエンド選択とハンドル連鎖

利用者がバックエンド名を指定する必要はありません。統一 IR の構造とフラグに応じてコンパイラが最適バックエンドを自動選択し、`handle`（例: `h_sol_7f3a`）を返します。

- **ハンドル連鎖例**:
  - `verify`（`undetermined`）→ `plan-obs --from h_ver_...`
  - `solve` → `show h_sol_...#0 --evidence` → `verify --on h_sol_...#0`
  - `solve`×2（または 3+）→ `compose --merge h_a#0 h_b#0`
  - `solve` → `diff v1 --on h_sol_...#0` / `tla export --on h_sol_...#0`
- **スナップショット束縛と型全体への全称条件**: `--bind param=@snapshot/subject` で特定個体に束縛でき、未束縛のエンティティ引数は対象スナップショット内の適合個体すべてに展開されます。`forall x: E` のような型全体に対するルールを確定するには `.archmap` に `complete E`（`archsig record --complete ... [--where field==subj]`）を記録します。未記録時は `undetermined`（`unobserved_dependency`）となり、反例発見時は `refuted` が保存されます。
- **未観測項目がある場合の修復判定と移行経路チェック**: `solve` / `plan-obs` は有限な未観測組み合わせ全体で解の存在・一意性・共通修正案の有無と最小の追加確認セットを算出します。`compose --migrate` は等コストの代替最適経路と、フェーズ条件付き移行での危険な直接切替（drain 等を経ない即座の切替）を検証します。
- **`--jobs N` の決定論性**: `--jobs 1` と `--jobs 4` は出力順序・JSON・SHA-256 ともにバイト完全一致します。

---

## 4. 代表的な実用コマンド例

```sh
# 1 排他トランザクションでの一括記録（stdin の JSONL から投入）
archsig record --map maps/topology.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_timeouts","via":"static_analysis","mode":"observed","at":"src/gateway_timeouts.ts:1-6","subject":"t1:TimeoutChain","set":{"gateway_ms":"1000","auth_ms":"180","db_ms":"40","overhead_ms":"750"}}
EOF

# 型全体全称 `forall x: TimeoutChain` を確定するための網羅宣言（--complete）
archsig record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-6 \
  --complete ServiceTopology.TimeoutChain

# 1 invariant あたりの違反列挙上限を変更（既定 50 件、または max_enum_points 内の全件）
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# 必須要件（required）に加え任意チェック（optional）を非ブロッキング警告として併記監査（--locked は archsig lock 済み前提）
archsig verify --snapshot v_dev_defaults --include-optional --locked -H

# 特定の修正案がなぜ却下されるかを完全パッチ照会で一括診断（未指定欄は baseline 固定、=missing 可）
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# 複数の違反個体を独立修復して単一ハンドルへ合成（--jobs 決定論並列対応）
archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H

# Unified Diff ハンク行粒度で影響宣言を精密抽出し、影響ルールのみ増分再検証
git diff -U0 | archsig diff --impact --changed-diff -
archsig verify --from-diff h_dif_XXXXXX --baseline h_ver_YYYYYY -H

# 複数観測者スナップショット比較と人間確定候補の observed via human_adopted 昇格
archsig triage --compare obs_auditor obs_architect obs_qa -H
archsig record --map maps/cfg.archmap --adopt h_tri_XXXXXX#0 \
  --snapshot v2_adopted --extends v1 --origin human_adjudicated

# 保存済みハンドルの判定根拠をオフライン照会（-H で 4 セクション・ir_sync 状態を表示）
archsig explain h_sol_XXXXXX -H

# TLA+ 仕様導出（既定でデッドロック検査有効、--no-check-deadlock で無効化）と TLC ログ還流
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```
