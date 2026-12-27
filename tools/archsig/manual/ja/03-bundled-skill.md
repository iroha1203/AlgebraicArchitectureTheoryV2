# 第 3 章: 同梱 SKILL ガイド（専門 5 本＋統合＋ヘルプ）

[← 第 2 章: クイックスタート](02-quickstart.md) | [目次へ戻る](README.md) | [第 4 章: 入出力の仕組みと読み方へ進む →](04-inputs-and-outputs.md)

## 1. SKILL を主入口として使う理由と配置手順

実コードから設計モデルを作る作業では、型の抜け漏れ、テストコードの誤混入、推測値の確定扱い（`0`/`false` 埋め）、結論識別子の混入、ソース行移動による陳腐化見落としが起きやすくなります。ArchSig v0.6.1 は用途別に整理した **7 本の同梱 SKILL** と共有リファレンス基盤（`skills/_shared/`）を提供し、これらを標準ワークフローと禁止規律で防止しながら `archsig` の 16 コマンドを安全に駆動します。

| 区分 | SKILL 名 | 主な用途・前提 |
| --- | --- | --- |
| **専門（日常開発）** | `archsig-spec-check` | 仕様書・PRD・設計規約・コーディングルールを渡し、コードの適合性・未観測点・矛盾をチェックする |
| **専門（日常開発）** | `archsig-diff-check` | PR / ローカル差分の影響範囲と回帰をチェックする（`diff --impact --changed -`, `verify --from-diff`。**既存ワークスペース前提**。未構築時は推測で作らず、初期 Law 作成を案内して停止） |
| **専門（QA・テスト設計）** | `archsig-test-design` | 統一 Law から Evaluator 検算済みのテスト仕様（`plan-obs --test-cases`）とテスト漏れ診断（`--coverage`）、PR/TLC リグレッション計画（`--from-diff`, `--from-tla`）を導出する |
| **専門（日常開発）** | `archsig-design-explore` | 違反の最小修復案、構造再利用（`solve --from`）、設計案の比較、将来要求耐性、内部置換可否、段階移行計画を探索する |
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
$archsig-observe を使い、repo=<対象リポジトリパス>（--root）、work=<一時出力先>（ソースツリーと分離）でワークスペースを初期化してください。
保存したいルール: Domain 層から Infra 層への直接依存を禁止し、各モジュールのファンアウト上限を守ること。
許容変更: 依存先の差し替え（from は fix）。まず静的解析出力を static_analysis、コード読解を llm_candidate として記録し、verify / triage / solve まで実行して結果を報告してください。
```

## 3. SKILL が回す標準 4 ステップ（初期一括観測と鮮度回復規律）

1. **バイナリ確認と初期化**: 3 段階検索で `archsig version`（`semantics: "archsig/0.6.0"`）を確認し、ソース対象（`--root`）と書込み先（`$work`）を分離して `archsig init --name ... --root ... --dir "$work/ws"` を実行します。`init` 直後の `archsig.workspace` は各配列が空（`schemas []; laws []; maps [];`）のため、最初の `.atoms` / `.law` / `.archmap` を登録してから次段へ進みます。
2. **規模に応じた観測記録と由来分離**:
   - **小規模・差分追加**: `archsig record`（単発コマンド）で型検査・ロック更新付きで記録します。検証済みハンドルを `proposed` スナップショットへ実体化する場合は `archsig record --on <handle>#<idx>` を用います（`observed` 由来を汚染しません）。
   - **初期一括構築（50〜100 個体以上や静的解析出力）**: Rust / TypeScript / Python / Go の解析 JSON や OpenAPI/SQL から `.archmap` または JSONL を生成し、`archsig record --batch -` で一括投入したうえで `fmt` → `lock` → `status --freshness` を通します（`via static_analysis` はパーサ・コンパイラ等の構造化出力に限定し、文字列検索や LLM 読解は `--via llm_candidate`・競合時は `--candidate` に分離）。テストコードは `observed` から除外し、文脈キーワード（`version`, `limit`, `cost` 等）もそのままフィールド名に使えます。
3. **検証・探索・ハンドル連鎖と TLA+ 連携**: `fmt --check` と `status --freshness` を通したうえで、`verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff` を実行します。`show <handle>#0 --evidence` や `verify --on <handle>#0`、`verify --from-diff <diff-handle>`、`solve --from <handle>`、`compose --merge`、`plan-obs --from` でハンドルを連鎖し、`when` ガード付き操作の有界モデル検査には `tla export` → TLC → `tla ingest` を使います（`--jobs N` を指定しても結果と証跡は `N=1` と 1 バイト単位で一致します）。
4. **4 段階の鮮度回復・実コード反映・差分比較**:
   - ソース変更後は ① `status --freshness` と `diff --impact`（`--changed -` stdin パイプおよび未モデル化パス検知に対応）で影響を特定し、② 行ずれ（`line_shifted`）は `archsig lock --relocate` で自動追従します。
   - ③ 内容変化（`stale_content`）は対象行を再読解し、仕様・値が変わっていれば `v2 extends v1` を記録、意味不変を確認したアンカーだけ `archsig lock --rehash --anchor "rel/path:L1-L2"` で個別更新します（`--anchor` なしの `--rehash` は陳腐化隠蔽を防ぐため原則禁止）。
   - ④ `proof_scope`（`exact_algebraic_model` / `bounded_model_check`）を確認し、人間承認後に実コードへ適用したうえで `archsig diff v1 v2` と実テストで最終確認します。

## 4. 共有リファレンス構成（`skills/_shared/`）とアセット検証スクリプト

各 SKILL は必要に応じて `skills/_shared/references/` 配下の 8 本を参照します。

- `core-rules.md`（バイナリ 3 段階解決・層分離・5 つの混同禁止ルール・4 段階鮮度回復規律・4 つの HumanGate の基準定義） / `cli-workflow.md`（全 16 コマンド・終了コード 10 種・`UndeterminedCode` 26 種の 4 分類回復手順） / `inputs-and-dsl.md`（統一 DSL 構文・7 プリミティブ・`Ref`/`Owned`/`arrow`/`Set`/`Map`/`forall`/`match` 見本） / `shigure-routing.md`（自然言語の課題別ルーティング表） / `static-analysis-intake.md`（言語・OpenAPI/SQL 別の静的解析抽出レシピと `triage`） / `observation-discipline.md`（使用文脈読解と 4 段階ロック鮮度回復） / `tla-bridge.md`（導出可能条件・TLC 実行・`TlcCheckRecord`・還流 6 区分） / `common-loop.md`（規模別反復と `compose` 連携）

環境導入後はソースディレクトリと分離した作業領域で次を実行し、全 10 アセット（UC-1〜UC-10）・エラーケース・全 7 SKILL のリンク切れがないことを一括確認できます（Python・`jq` 不要）。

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
