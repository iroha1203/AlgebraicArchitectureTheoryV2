# 第 3 章: 同梱 SKILL ガイド（専門 5 本＋統合＋ヘルプ）

[← 第 2 章: クイックスタート](02-quickstart.md) | [目次へ戻る](README.md) | [第 4 章: 入出力の仕組みと読み方へ進む →](04-inputs-and-outputs.md)

## 1. SKILL を主入口として使う理由と配置手順

実コードから設計モデルを作る作業では、型の抜け漏れ、テストコードの誤混入、推測値の確定扱い（`0`/`false` 埋め）、結論識別子の混入、ソース行移動による陳腐化見落としが起きやすくなります。ArchSig v0.6.1 は用途別に整理した **7 本の同梱 SKILL** と共有リファレンス基盤（`skills/_shared/`）を提供し、これらを標準ワークフローと禁止規律で防止しながら `archsig` の 16 コマンドを安全に駆動します。

| 区分 | SKILL 名 | 主な用途・前提 |
| --- | --- | --- |
| **専門（日常開発）** | `archsig-spec-check` | 仕様書・PRD・設計規約・本番硬化プロファイル（`verify --include-optional`）を渡し、コードの適合性・未観測点・競合収束（`triage` / `triage --compare` → `record --adopt`）をチェックする |
| **専門（日常開発）** | `archsig-diff-check` | PR / ローカル差分の影響範囲と回帰をチェックする（`diff --impact --changed-diff -` / `--changed -`, `verify --from-diff`。**既存ワークスペース前提**。未構築時は推測で作らず、初期 Law 作成を案内して停止） |
| **専門（QA・テスト設計）** | `archsig-test-design` | 統一 Law から Evaluator 検算済みのテスト仕様（`plan-obs --test-cases`）とテスト漏れ診断（`--coverage`）、PR/TLC リグレッション計画（`--from-diff`, `--from-tla`）を導出する |
| **専門（日常開発）** | `archsig-design-explore` | 違反の最小修復案（複数個体の独立修復 `--each-violating` 含む）、構造再利用（`solve --from`）、設計案の比較、将来要求耐性、内部置換可否、段階移行計画を探索する |
| **専門（理解・可視化）** | `archsig-visualize` | ワークスペースとソースコードを下見した上で人間へヒアリングし、Layer 1（クラス図・関数呼び出し図等のコード構造）と Layer 2+（デフォルメした幾何・Law）を双方向連動させた単一 HTML を生成する（非破壊） |
| **統合（何でも屋）** | `archsig-observe` | 複合タスク、大規模初期構築、TLA+ 連携（`tla export`/`ingest`）、複数サービス統合、トレース復元など全 16 コマンドを横断する |
| **ガイド（非破壊）** | `archsig-help` | ファイルを変更せず、リファレンス・マニュアルから最適な SKILL・DSL・コマンド列・エラー回復手順を提案する |

### 主要 AI エージェント別の配置方法

配布アーカイブを展開したディレクトリを `$bundle` とすると、**`skills/_shared/` と利用する SKILL フォルダ（または `skills/` 配下一式）を同じ親ディレクトリへ配置**します。

- **OpenAI Codex / Claude Code / 汎用ワークスペース**: 対象プロジェクトまたはユーザー設定のスキル配置先（例: Codex は `.codex/skills/` または `$CODEX_HOME/skills/`、Claude Code は `.claude/skills/`）へ `skills/_shared/` と各 `skills/archsig-*/`（`agents/openai.yaml` を含む）をコピーします。
- **バンドル外へコピーした場合のバイナリ解決**: 各実行 SKILL は ① 明示指定または環境変数 `$ARCHSIG_BIN` → ② スキル相対パス `"$skill/../../bin/archsig"` → ③ `$PATH` 上の `command -v archsig` の 3 段階で実行バイナリを解決し、`archsig version` で `format: "archsig.response/1"`・`semantics: "archsig/0.6.0"` を確認します。いずれにも見つからない場合は未検証として停止し、エージェントが独自にビルドすることはありません。

## 2. AI エージェントへの依頼テンプレート（4 つの観点で整理）

SKILL は受け取った依頼を最初に次の 4 つの観点へ整理します。対象コードベース（`--root`）と出力先ワークスペース（`$work`）を分離して渡すのが実戦の基本です。

1. **現状の実装**: 対象リポジトリのどのモジュール・ファイル・操作を固定リビジョンで読むか
2. **保存する設計ルール（`invariant required`）**: 変更前後で絶対に壊してはならない仕様・整合条件
3. **許容変更（`change`）**: 修正してよいフィールドと、変更を禁止して固定（`fix`）する対象
4. **目的条件**: 検証、修復探索、パレート最適化、複数 PR 統合、段階移行、QA テスト設計、将来要求耐性のどれを求めるか

```text
# 基本例 1: 仕様書・PRD の初回適合チェックと未観測点の洗い出し
$archsig-spec-check を使い、repo=<対象リポジトリ>（--root）、work=<一時出力先> で初期チェックしてください。
確認したい仕様: docs/spec.md に書かれた API 認証前提・状態遷移ガード・層間依存（UI から DB への直接依存禁止）を .atoms / .law へ整理し、
既存コードの観測を archsig record で記録した上で、verify → 未観測や曖昧点があれば plan-obs --from → 複数ソースや複数観測者間の食い違いがあれば triage / triage --compare まで実行してください。
```

```text
# 基本例 2: 日常の PR 差分チェック＋差分連動 QA テスト設計＋対話 HTML 可視化
$archsig-diff-check・$archsig-test-design・$archsig-visualize を使い、既存ワークスペース work=<既存ワークスペース> でこの PR 差分を確認してください。
1) git diff -U0 main...HEAD を diff --impact --changed-diff - へ渡し、鮮度回復（lock --relocate / 個別再確認）のうえ verify --from-diff で回帰有無を確認。
2) 変更影響を受ける Law から plan-obs --test-cases --from-diff で優先回帰テストケースを導出。
3) レビュー共有用に $archsig-visualize でコード構造（Layer 1）と Law 幾何（Layer 2+）の単一 HTML を出力してください。
```

```text
# 応用例 3: IaC × 設定 × アプリ越境の本番硬化監査＋網羅診断と差分 QA 圧縮
$archsig-spec-check と $archsig-test-design を使い、repo=<対象リポジトリ>（--root）、work=<一時出力先> で監査してください。
保存したいルール: Terraform の KMS 暗号化・90 日保持上限、Kubernetes の TLS とボディ上限 10 MiB、TypeScript セッションの Secure Cookie・SameSite・CORS 認証制約を単一 Law で貫通チェックする（必須は invariant required、推奨・開発用デフォルト設定の確認は invariant optional に分離して verify --include-optional）。
ファイル単位で subject を分け、変更頻度の低いマニフェストをスナップショット起点にして、verify --include-optional → plan-obs --coverage → diff --impact --changed-diff - → plan-obs --test-cases --from-diff まで実行してください。
```

```text
# 応用例 4: 結合タイムアウト制約の無回帰修復＋3 本の並行 PR の高次意味コンフリクト検査
$archsig-design-explore と $archsig-diff-check を使い、既存ワークスペース上で以下を検証してください。
1) ゲートウェイ期限・認証 SLA 上限・DB クエリ安全帯が連動する違反に対し、候補案を編集前に --why-not で検証し、solve --optimize scope,cost から solve --from <pareto>#0 で無回帰パッチを合成（独立した複数違反個体は solve --each-violating も活用）。
2) 互いに素なファイルを編集する 3 本の PR ハンドルを compose --merge h1#0 h2#0 h3#0 --law-module PoolBudgetPolicy で合流し、高次意味競合の有無を判定してください。
```

```text
# 応用例 5: 将来要求耐性の比較＋ゼロダウンタイム段階移行＋TLA+ 連携
$archsig-observe を使い、現行設計と代替設計を solve --future-req --compare-law で比較し、さらに compose --migrate で危険な 1 ステップ直接切替を排除した安全な多段階移行経路を探索してください。
数値ガード付き状態遷移を含む操作については tla export → TLC → tla ingest → plan-obs --test-cases --from-tla まで接続して報告してください。
```

## 3. SKILL が回す標準 4 ステップ（初期一括観測と鮮度回復規律）

1. **バイナリ確認と初期化**: 3 段階検索で `archsig version`（`semantics: "archsig/0.6.0"`）を確認し、ソース対象（`--root`）と書込み先（`$work`）を分離して `archsig init --name ... --root ... --dir "$work/ws"` を実行します。`init` 直後の `archsig.workspace` は各配列が空（`schemas []; laws []; maps [];`）のため、最初の `.atoms` / `.law` / `.archmap` を登録してから次段へ進みます。
2. **規模に応じた観測記録と取得手段の分離**:
   - **小規模・差分追加**: `archsig record`（単発コマンド）で型検査・ロック更新付きで記録します。検証済みハンドルを `proposed` スナップショットへ実体化する場合は `archsig record --on <handle>#<idx>` を、人間が確認した `triage` / `triage --compare` 候補を `observed via human_adopted` へ昇格する場合は `archsig record --adopt <triage_handle>#<idx>` を用います（`observed` 事実を無断汚染しません）。`static_analysis` 確定スロットへの `llm_candidate` 異値上書きは自動遮断（`cross_origin_overwrite_blocked`, exit `65`）されるため、食い違いは `--candidate` と `triage` へ分離します。
   - **初期一括構築（50〜100 個体以上や静的解析出力）**: Rust / TypeScript / Python / Go の解析 JSON や OpenAPI/SQL から `.archmap` または JSONL を生成し、`archsig record --batch -` で一括投入したうえで `fmt` → `lock` → `status --freshness` を通します（`via static_analysis` はパーサ・コンパイラ等の構造化出力に限定し、文字列検索や LLM 読解は `--via llm_candidate`・競合時は `--candidate` に分離）。テストコードは `observed` から除外し、文脈キーワード（`version`, `limit`, `cost` 等）もそのままフィールド名に使えます。
3. **検証・探索・ハンドル連鎖と TLA+ 連携**: `fmt --check` と `status --freshness` を通したうえで、`verify`（`--include-optional` 含む） / `solve`（`--each-violating` 含む） / `compose` / `triage`（`--compare` 含む） / `plan-obs` / `diff` を実行します。`show <handle>#0 --evidence` や `verify --on <handle>#0`、`verify --from-diff <diff-handle>`、`solve --from <handle>`、`compose --merge`、`plan-obs --from` でハンドルを連鎖し、`when` ガード付き操作の有界モデル検査には `tla export` → TLC → `tla ingest` を使います（`--jobs N` を指定しても結果と証跡は `N=1` と 1 バイト単位で一致します）。
4. **4 段階の鮮度回復・実コード反映・差分比較**:
   - ソース変更後は ① `status --freshness` と `diff --impact`（Unified Diff ハンク行粒度の `--changed-diff -` およびパス入力 `--changed -`、未モデル化パス検知に対応）で影響を特定し、② 行ずれ（`line_shifted`）は `archsig lock --relocate` で自動追従します。
   - ③ 内容変化（`stale_content`）は対象行を再読解し、仕様・値が変わっていれば `v2 extends v1` を記録（明示 `--at` の再観測アンカーは `archsig.lock` も自動同期されます）、意味不変を確認したアンカーだけ `archsig lock --rehash --anchor "rel/path:L1-L2"` で個別更新します（`--anchor` なしの `--rehash` は陳腐化隠蔽を防ぐため原則禁止）。
   - ④ `proof_scope`（`exact_algebraic_model` / `bounded_model_check`）を確認し、人間承認後に実コードへ適用したうえで `archsig diff v1 v2` と実テストで最終確認します。

## 4. 共有リファレンス構成（`skills/_shared/`）とアセット検証スクリプト

各 SKILL は必要に応じて `skills/_shared/references/` 配下の 9 本を参照します。

- `core-rules.md`: バイナリ 3 段階解決・層分離・5 つの混同禁止ルール・4 段階鮮度回復規律・4 つの HumanGate の基準定義
- `advanced-patterns.md`: 日常の基本から段階的に発展する 6 つの高度モデリングパターンと本番運用・大規模チューニング指針
- `cli-workflow.md`: 全 16 コマンド・終了コード 10 種・`UndeterminedCode` 26 種の 4 分類回復手順
- `inputs-and-dsl.md`: 統一 DSL 構文・7 プリミティブ・`Ref`/`Owned`/`arrow`/`Set`/`Map`/`forall`/`match` 見本
- `shigure-routing.md`: 自然言語の課題別ルーティング表
- `static-analysis-intake.md`: 言語・OpenAPI/SQL 別の静的解析抽出レシピと `triage`
- `observation-discipline.md`: 使用文脈読解と 4 段階ロック鮮度回復
- `tla-bridge.md`: 導出可能条件・TLC 実行・`TlcCheckRecord`・還流 6 区分
- `common-loop.md`: 規模別反復と `compose` 連携

環境導入後はソースディレクトリと分離した作業領域で次を実行し、全アセット（UC-1〜UC-12・`profile-production-hardening`）・エラーケース・全 7 SKILL のリンク切れがないことを一括確認できます（Python・`jq` 不要）。

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

## 5. 人間へ返される 4 つの判断関門（`HumanGate`）

計算や事実読解の途中で AI が単独で決めてはならない局面では、`next_actions[]` の `ask_human` として次の 4 関門のいずれかが返ります。

| 関門コード | 人間が確認・決定すること |
| --- | --- |
| `adopt_required_law` | 実装の慣習や仕様候補を、今後も守るべき `required invariant` として採用するか |
| `confirm_observation` | `via llm_candidate` の読解や複数候補が競合している箇所のうち、どれを確定事実とするか |
| `review_constraints_or_scope` | 解なし（`refuted`）や計算上限・有界検査限界到達時に、どの保存ルール・許容変更範囲・上限値を見直すか |
| `choose_among_solutions` | 複数の有効候補解（`#0, #1, ...`）や最小変更範囲・追加観測計画のどれを採用するか |
