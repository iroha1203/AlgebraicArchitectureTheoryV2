---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "CLI 16コマンドリファレンス — ArchSig v0.6.1"
heading: "CLI コマンドリファレンス（全 16 コマンド）"
eyebrow: "DOCS // CLI REFERENCE"
description: "ArchSig v0.6.1 の完全 CLI リファレンス：全 16 コマンド一覧、20 の共通グローバルフラグ、自動バックエンド選択、ハンドル連鎖（h_...#0）、代表的な実用パターン。"
order: 265
llmsLabel: "ArchSig Docs: CLI Reference (JA)"
---

> **このページでわかること**: ArchSig v0.6.1 の全 16 コマンド、全 20 個の共通グローバルフラグ、そして結果ハンドル（`h_...#0`）を使ったコマンド連携の仕組みを一覧で引けます。よく使うコマンド例もそのままコピーして使えます。

すべてのフラグは `--flag value` と `--flag=value` の両方で書けます。各コマンドの詳しいオプションは `archsig help <COMMAND>` または `archsig <COMMAND> --help`（`-h`、`archsig tla export --help` / `archsig tla ingest --help` を含む）で確認できます。選んだモードと両立しないフラグは黙って無視されず、終了コード `64`（`conflicting_flags`）で明示的に止まります。

## 1. 全 16 コマンド一覧

| カテゴリ | コマンド | できること・構文 |
| --- | --- | --- |
| 準備・保守 | `init` | ワークスペースとディレクトリ雛形を作成: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL ファイルを整形・書式チェック: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | `archsig.lock` の検査・行移動追従・明示的な再ハッシュ（ズレたダイジェストは無断上書きしない）: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | `.archmap` と明示 `--at` アンカーの `archsig.lock` を排他ロック（`.archsig/write.lock`）下で原子更新（`static_analysis`/`human_adopted` への矛盾する `llm_candidate` 上書きを遮断、`--batch`・`--on`・`--adopt` 対応）: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|-> \| --on HANDLE[#IDX] --snapshot ID \| --adopt TRIAGE_HANDLE[#IDX] --snapshot ID)` |
| 準備・保守 | `status` | 入力の一括チェック・宣言一覧・未観測一覧・ロック鮮度の確認: `archsig status [--freshness]` |
| 中核計算 | `verify` | 設計ルールの検証（既定では 1 invariant あたり最大 50 件、`--include-optional` で推奨チェックを非ブロッキング警告表示）、`view` 評価、増分再検証（`--from-diff`）、連続操作チェック、局所修正可否判定: `archsig verify [--snapshot S] [--law-module M] [--target DECL]... [--max-violations N \| --all-violations] [--include-optional] [--eval V \| --on H \| --from-diff H [--baseline H] \| --all-words [--op OP]... \| --closed-scope]` |
| 中核計算 | `solve` | 修正案の探索（`--each-violating` 複数個体一括修復・最小差分優先）、先行ハンドル再利用（`--from`）、最小変更範囲・コスト最適化、解なし診断、将来要求比較、却下理由確認: `archsig solve (--change DECL \| --from HANDLE [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL] [--req-dir P=V]...) [--snapshot S \| --on H] [--law-module M] [--each-violating] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| 中核計算 | `compose` | チーム別モデル結合、並行 PR 合流（`--law-module MOD` 絞り込み可）、公開 API 不足検出、内部差し替え検証、段階移行計画、粗い仕様と細かい実装の比較: `archsig compose (--assemble \| --merge ... [--law-module MOD] \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| 中核計算 | `triage` | 複数情報源の食い違い優先順位付け（有限列挙・有限 `Text` 候補対応）、複数観測者スナップショット比較（`--compare`）、サービス間 ID 別名の同一性判定: `archsig triage ([--snapshot S] \| --compare S1 S2... \| --aliases ...) [--law-module M] [--target DECL]...` |
| 中核計算 | `plan-obs` | 次観測計画、複数解釈の適応計画、トレース最小復元・予測、操作グラフ判定、公開境界十分性チェック、Law 駆動 QA テスト仕様・カバレッジ盲点診断: `archsig plan-obs (--from H \| --interpretation ID [--goal G] [--observe K=V]... [--adaptive] \| --from-trace ID [--predict W]... \| --op-graph [--snapshot S] [--expose E]... [--law-module M] \| --check-fibers \| --test-cases [--from-diff H \| --from-tla H \| --on H] \| --coverage)` |
| 中核計算 | `diff` | 変更ファイル（`--changed`）または Unified Diff ハンク（`--changed-diff -`、`unmodeled_changed_path` 分離）から影響ルールを抽出、またはスナップショット／修正候補どうしの差分比較: `archsig diff (--impact [--changed PATH\|-] [--changed-diff PATH\|-] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドルの詳細・候補の割当値・`evidence.json` を表示: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `explain` | 判定根拠（観測事実・適用範囲・バックエンド／証跡・`ir_sync` と `drifted` 時の再実行案内）をオフライン表示: `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]`（`-H` で 4 セクション表示） |
| 照会・連携 | `tla` (`export` / `ingest`) | 双方向 TLA+/TLC 連携（`--from-mapping`・複数主体・`--op`・`--state-constraint`・`--eventually`/`--fairness`・6 区分取り込み＋タイムライン）: `archsig tla export ...` / `archsig tla ingest ...` |
| 情報 | `version` | バイナリ版（`0.6.1`）・出力形式（`archsig.response/1`）・仕様バージョン（`archsig/0.6.0`）を表示: `archsig version` |
| 情報 | `help` | コマンド一覧と共通グローバルフラグを表示: `archsig help [COMMAND]` |

## 2. 全 20 の共通グローバルフラグ

| フラグ | 役割 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` のパスを明示 | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードのルートディレクトリを上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイルを指定（複数回・CSV 可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイルを指定（複数回・CSV 可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイルを指定（複数回・CSV 可） | `workspace.maps` |
| `--locked` | `archsig.lock` の更新を禁止し、鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイルの鮮度チェックを省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | コマンドキャッシュを使わず毎回すべて再計算 | 無効 |
| `-H`, `--human` | 人間向けの読みやすい表示（`--format human` の省略形） | `json` |
| `--format json\|pretty\|human` | 標準出力の形式（既定は決定論的な 1 行 JSON） | `json` |
| `--full-evidence` | `evidence.json` の全文を標準出力に展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限を上書き（複数回可） | `workspace` / 既定値 |
| `--timeout DURATION` | タイムアウト時間（`500ms`, `30s`, `2m`, `1h`）→ exit `124` | 無制限 |
| `--jobs N` | 決定論的な並列ワーカー数（`--jobs 1` とバイト単位で完全一致） | `1` |
| `--max-file-bytes N` | 読み込むファイルの最大サイズ（バイト） | `67108864`（64 MiB） |
| `--out DIR` | 出力先ディレクトリ（`response.json`, `evidence.json`, TLA+ ファイル） | `.archsig/` のみ |
| `--overwrite` | 既存の `--out DIR` への上書きを許可（symlink は常に拒否） | 無効 |
| `--create-parents` | `--out DIR` などの足りない親ディレクトリを作成 | 無効 |
| `--no-fsync` | 保存時の `fsync` を省略（使い捨てテスト向け） | 無効 |
| `--verbose` / `--progress` | 進捗状況と選ばれたバックエンドを stderr に出力 | 無効 |

## 3. ソルバ自動選択とハンドル連携

内部ソルバ名を自分で選ぶ必要はありません。ArchSig がコマンド・フラグ・統一 IR の形を見て、38 の厳密バックエンド（代数・有限域・整数 Smith Normal Form（SNF）・有界モデル検査）から最適なものを自動選択し、決定論的なハンドル（`h_<cmd3>_<hex>` / `h_...#0`）を返します。ハンドルをそのまま次のコマンドに渡して作業をつなげられます。

- **段階観測ループ**: `verify`（`undetermined`）→ `plan-obs --from <handle>` → `record` → `verify`
- **修正案の再利用と再検証**: `solve --optimize scope,cost` → `solve --from <handle>#0` → `explain <handle> -H` → `verify --on <handle>#0`
- **差分駆動の増分 CI・QA 圧縮**: `git diff -U0 | diff --impact --changed-diff -` → `verify --from-diff <h_dif>` / `plan-obs --test-cases --from-diff <h_dif>`
- **複数観測者の収束**: `triage --compare s1 s2 s3` → `record --adopt <h_tri>#0`
- **並行 PR の合流チェック**: 複数の `solve` ハンドル → `compose --merge <h1#0> <h2#0> [<h3#0>] [--law-module M]`
- **TLA+ 往復から回帰テスト仕様へ**: `tla export` → TLC → `tla ingest` → `plan-obs --test-cases --from-tla <h_tla>`

押さえておきたい実行ルール:
- **対象の束縛と `forall` の網羅記録**: `--bind param=@snapshot/subject` で特定の対象に絞れます。未指定のエンティティ引数はスナップショット内の全対象へ展開されます。型全体に対する `forall x: E` を確定するには `archsig record --complete ...`（`complete E [where field == subj]`）が必要で、未記録のときは `undetermined`（`unobserved_dependency`）を返しつつ、見つかった具体反例（`refuted`）はそのまま報告します。
- **未観測があるときの修復判定と移行経路**: `solve` / `plan-obs` は有限な未観測組み合わせ全体で解の有無・一意性・共通修復案と最小の追加確認セットを算出します。`compose --migrate` は同コストの最適ルートを列挙し、フェーズ条件つきの危険な直接切替を弾きます。
- **並列実行でも結果が完全一致**: `--jobs 1` と `--jobs 4` では出力順序・JSON・`evidence.json` の SHA-256 まで 1 バイト単位で一致します。

## 4. すぐ使えるコマンド例

```sh
# 1. 複数の観測を 1 回の排他トランザクションで一括記録（stdin の JSONL から）
archsig record --map maps/topology.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_timeouts","via":"static_analysis","mode":"observed","at":"src/gateway_timeouts.ts:1-6","subject":"t1:TimeoutChain","set":{"gateway_ms":"1000","auth_ms":"180","db_ms":"40","overhead_ms":"750"}}
EOF

# 2. 必須ルールと非ブロッキングな推奨チェック（optional）を併せて監査
archsig verify --snapshot v_dev_defaults --include-optional --locked -H

# 3. 特定案の却下理由を漏れなく確認、または複数違反個体の一括独立修復
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H
archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H

# 4. Unified Diff ハンクから影響ルールを抽出し、増分再検証・差分 QA テスト圧縮を実行
git diff -U0 | archsig diff --impact --changed-diff -
archsig verify --from-diff h_dif_XXXXXX --baseline h_ver_YYYYYY -H
archsig plan-obs --test-cases --from-diff h_dif_XXXXXX --snapshot v2_hardened -H

# 5. 複数観測者のスナップショットを比較し、人間確定を --adopt で昇格
archsig triage --compare obs_auditor obs_architect obs_qa -H
archsig record --map maps/cfg.archmap --adopt h_tri_XXXXXX#0 \
  --snapshot v2_adopted --extends v1 --origin human_adjudicated

# 6. TLA+ 仕様を出力（既定でデッドロック検査オン）して TLC ログを取り込む
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0 -H
```

レスポンス形式（`archsig.response/1`）と全 10 終了コードの詳細は [Unified DSL と入出力仕様](../dsl/) をご覧ください。
