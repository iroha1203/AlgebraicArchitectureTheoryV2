# 第 3 章: 同梱 SKILL（`archsig-observe`）ガイド

[← 第 2 章: クイックスタート](02-quickstart.md) | [目次へ戻る](README.md) | [第 4 章: 入出力の仕組みと読み方へ進む →](04-inputs-and-outputs.md)

## 1. SKILL を主入口として使う理由

実コードから設計モデルを作る作業では、型の抜け漏れ、テストコードの誤混入、推測値の確定扱い（`0`/`false` 埋め）、結論識別子の混入、ソース行移動による陳腐化見落としが起きやすくなります。同梱 SKILL（`skills/archsig-observe/SKILL.md`）はこれらを標準ワークフローと禁止規律で防止し、`archsig` の 15 コマンドを安全に自動駆動します。

## 2. AI エージェントへ依頼するときの 4 つ組整理

SKILL は受け取った依頼を最初に次の 4 つ組へ分解します。

1. **現状の実装**: 対象リポジトリのどのモジュール・ファイル・操作を固定リビジョンで読むか
2. **保存する設計ルール（`invariant required`）**: 変更前後で絶対に壊してはならない仕様・整合条件
3. **許容変更（`change`）**: 修正してよいフィールドと、変更を禁止して固定（`fix`）する対象
4. **目的条件**: 検証、修復探索、パレート最適化、複数 PR 統合、段階移行、将来要求耐性のどれを求めるか

## 3. SKILL が回す標準 4 ステップ

1. **バンドルと環境の固定**: `archsig version` で `semantics: "archsig/0.6.0"` を確認し、ソース対象と書込み先作業領域（`$work`）を分離して `archsig init` でワークスペースを準備する。
2. **文脈読解と統一 DSL 入力作成**: 静的解析ツールを実際に実行できた事実は `--via static_analysis`、LLM の直接読解は `--via llm_candidate`、仕様書の規定は `specification via human_adopted` として `archsig record` で型検査付きで記録する（未確認の対立解釈は `--candidate` に分離）。
3. **検証・探索・ハンドル連鎖実行**: `fmt --check` と `status --freshness` を通したうえで、`verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff` を実行し、返却される `handle`（`h_...#0`）と `next_actions[]` に沿って次段を連鎖する。
4. **結果解釈・コード反映・差分比較**: `proof_scope`（`exact_algebraic_model` / `bounded_model_check`）を確認し、人間承認後に実コードへ適用したうえで、新スナップショット `v2 extends v1` を記録して `archsig diff v1 v2` で改善・退行を確認する。

## 4. 人間へ返される 4 つの判断関門（`HumanGate`）

計算や事実読解の途中で AI が単独で決めてはならない局面では、`next_actions[]` の `ask_human` として次の 4 関門のいずれかが返ります。

| 関門コード | 人間が確認・決定すること |
| --- | --- |
| `adopt_required_law` | 実装の慣習や仕様候補を、今後も守るべき `required invariant` として採用するか |
| `confirm_observation` | `via llm_candidate` の読解や複数候補が競合している箇所のうち、どれを確定事実とするか |
| `review_constraints_or_scope` | 解なし（`refuted`）や計算上限到達時に、どの保存ルール・許容変更範囲・上限値を見直すか |
| `choose_among_solutions` | 複数の有効候補解（`#0, #1, ...`）や最小変更範囲・追加観測計画のどれを採用するか |
