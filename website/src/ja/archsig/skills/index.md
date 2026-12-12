---
layout: archsig.njk
lang: ja
navSection: skills
docsLayout: true
title: "同梱 SKILL 6本 — ArchSig v0.6.0"
heading: "AI エージェント向け同梱 SKILL 6本と可視化ガイド"
eyebrow: "PRODUCT // BUNDLED SKILLS"
description: "ArchSig v0.6.0 の同梱 SKILL 6本（archsig-help / spec-check / diff-check / design-explore / visualize / observe）の選択マトリクス、導入手順、HumanGate、archsig-visualize 単体 HTML 可視化ガイド。"
order: 254
llmsLabel: "ArchSig Bundled SKILLs (JA)"
---

実コードから設計モデルを作る作業では、型の抜け漏れ、テストコードの混入、推測値の確定扱い（`0`/`false` 埋め）、結論識別子の混入、ソース行移動による陳腐化の見落としが起きやすくなります。ArchSig {{ site.archsigVersion }} は用途別に整理した **6 本の同梱 SKILL** と共有リファレンス基盤（`skills/_shared/`）を備え、これらを標準ワークフローと禁止規律で防ぎながら全 16 コマンドを安全に駆動します。

## 1. SKILL 選択マトリクス

| やりたいこと | 推奨 SKILL | 区分・前提 | 主な使用コマンド |
| --- | --- | --- | --- |
| *「ArchSig でできるか知りたい／最適な SKILL・DSL・コマンドを相談したい」* | **`archsig-help`** | ガイド（**読み取り専用**・ファイル無変更） | `version`, `help` |
| *「仕様書・PRD・設計規約・コーディングルールにコードが適合するか検査したい」* | **`archsig-spec-check`** | 専門（日常開発） | `init`, `record`, `verify`, `plan-obs`, `triage` |
| *「PR やローカル差分の影響範囲・回帰・鮮度ずれをチェックしたい」* | **`archsig-diff-check`** | 専門（**既存ワークスペース前提**。未構築時は初期 Law 作成を案内して停止） | `status --freshness`, `diff --impact`, `lock`, `record`, `verify`, `compose --merge` |
| *「違反の最小修復案、設計案比較、将来要求耐性、段階移行計画を探索したい」* | **`archsig-design-explore`** | 専門（日常開発） | `solve`（`--optimize`, `--future-req`, `--diagnose`, `--why-not`）, `verify --on`, `compose` |
| *「コードがどう Law を実装しているか、単体 HTML 図で直感的に可視化したい」* | **`archsig-visualize`** | 専門（コード・モデル**非破壊**・単体 HTML 出力） | 読み取り専用 `status`, `verify`, `show`, `explain`, `diff` |
| *「ゼロからの大規模モデリング、TLA+ 往復、複数サービス統合、複合タスク」* | **`archsig-observe`** | 統合（全 16 コマンド対応） | 全 16 コマンド + `tla export` / `ingest` |

## 2. 注目 SKILL：`archsig-visualize`（Layer 1 コード＋Layer 2+ 幾何の単体 HTML 可視化）

`archsig-visualize` は、ArchSig ワークスペース（`.atoms` / `.law` / `.archmap` / 検証結果）と実ソースコードを読み取り、**1 枚の自己完結した対話 HTML ファイル**（インライン CSS / SVG / バニラ JS・外部 CDN 依存ゼロ）を生成して認知負債を削減する SKILL です。

### 設計原則：必ず 2 つの層を双方向連動で対にする

抽象的な幾何だけでも生のコードグラフだけでもなく、必ず **Layer 2+（幾何・Law）** と **Layer 1（コード構造）** を **縦方向の双方向リンク** で結びます。

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 2+ — アーキテクチャの幾何・Law（直感優先のデフォルメ表現）         │
│  階層は地層・境界は壁と門・不変条件は鍵と橋・データ流は川・違反は亀裂    │
└───────────────────────────────────▲─────────────────────────────────────┘
                                    │ ホバー＆クリックによる双方向ハイライト
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 1 — 実コード構造（エンジニアに馴染みのある図）                     │
│  クラス／型図・関数呼び出しグラフ・モジュール依存図                      │
│  ＋ Inspector Drawer で実コード抜粋（path:L1-L2）と ArchMap 記録を表示   │
└─────────────────────────────────────────────────────────────────────────┘
```

- **Layer 2+ の幾何要素を選ぶ／ホバーすると**、それを支える Layer 1 のクラス・関数・依存辺がハイライトされ、Inspector Drawer に実コード抜粋が開きます。
- **Layer 1 のコード要素を選ぶ／ホバーすると**、そのコードが関与する Layer 2+ の幾何領域・境界・Law がハイライトされます。
- **誠実さと追跡性**: キャンバス主役は日常のエンジニアリング語彙（各層 5〜15 ノードに整理、2〜4 ステップの Guided Tour と総評カード付き）とし、形式的な Law 式や ArchMap 記録は折りたたみ詳細へ配置します。未観測（`missing`）領域を緑や「OK」として描くことは厳禁です。

### 非破壊 5 ステップの可視化フロー

1. **事前偵察（読み取り専用）**: 質問の前に `archsig.workspace`・`*.atoms`・`*.law`・`*.archmap` とアンカー先の実コード（`@ "rel/path:L1-L2"`）を読み取ります。
2. **発見に基づくヒアリング（2〜3 問）**: 見つけた Law や注目点を短く共有したうえで、**対象スコープ**・**Layer 2+ の視点**（*境界と階層マップ* / *Law→コード実装ツアー* / *状態・データ流幾何* / *テンション・変更影響マップ*）・**Layer 1 のコード表現**（*クラス・型図* / *呼び出しグラフ* / *モジュール依存図*）を確認します。
3. **デフォルメと編集**: コードや判定を一切捏造せず、一目で掴める空間メタファーへ整理します。
4. **単体 HTML 生成**: 対象コードやモデルファイルを一切変更せず `$ws/views/<topic-slug>.html` だけを出力します（ヘッダー制御・総評カード・Guided Tour・Layer 2+ / Layer 1 縦積み SVG・Inspector Drawer を内蔵）。
5. **提示と反復**: 出力パス、図から読み取れる 3 つの要点、未観測点や `llm_candidate` のみの箇所・陳腐化アンカーの注意点を添え、深掘りや別視点への切替を提案します。

## 3. 導入手順と 3 段階バイナリ解決

展開した [{{ site.archsigVersion }} リリースアーカイブ]({{ site.archsigReleaseUrl }})（`$bundle`）から、**`skills/_shared/` と利用する `skills/archsig-*/` フォルダを同じ親ディレクトリへ配置**します。

- **OpenAI Codex**: `.codex/skills/` または `$CODEX_HOME/skills/`
- **Claude Code**: `.claude/skills/`
- **汎用エージェント環境**: `_shared/` と各 `archsig-*/`（`agents/openai.yaml` を含む）を並列に置けるスキルディレクトリ。

### 3 段階 CLI バイナリ自動解決

各実行 SKILL は次の順で `archsig` バイナリを解決します。

1. 明示指定パスまたは環境変数 `$ARCHSIG_BIN`
2. バンドル相対パス `"$skill/../../bin/archsig"`（Windows は `.exe`）
3. `$PATH` 上の `command -v archsig`

続いて `archsig version` で `format: "archsig.response/1"`・`semantics: "archsig/0.6.0"` を確認します。いずれにも見つからない・非互換の場合は未検証として停止し、エージェントが独自にソースビルドすることはありません。

導入後、全 6 SKILL のリンク・UC-1〜UC-10 アセット・負例契約をまとめて確認するには次を実行します（POSIX `sh` のみ、Python・`jq` 不要）。

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

## 4. 依頼テンプレートと標準ワークフロー

AI エージェントへの最初の依頼は、対象リポジトリ（`--root`）と書込み先ワークスペース（`$work`）を分離したうえで **4 つの観点** で伝えるとスムーズです。

1. **現状の実装**: 固定リビジョンで対象とするモジュール・操作・ファイル
2. **保存する設計ルール（`invariant required`）**: 変更前後で壊してはならない仕様・制約
3. **許容変更（`change`）**: 変更してよい項目（`allow`）と固定する境界（`fix`）
4. **目的条件**: 仕様検証、最小修復探索、パレート最適化、複数 PR 統合、可視化、段階移行

```text
$archsig-observe を使い、repo=/path/to/repo（--root）、work=/tmp/archsig-work（ソースツリーと分離）でワークスペースを初期化してください。
保存したいルール: Domain 層から Infra 層への直接依存を禁止し、各モジュールのファンアウト上限を守ること。
許容変更: 依存先の差し替え（from は fix）。
静的解析出力を static_analysis、コード読解を llm_candidate として記録し、verify / triage / solve まで実行して報告してください。
```

### `skills/_shared/` に組み込まれた規模対応と鮮度規律

- **規模別の観測記録**: 小規模な差分は単発の `archsig record`、50〜100 個体以上の初期構築や静的解析出力は `archsig record --batch -`（JSONL）または `.archmap` 生成＋`fmt`＋`lock` で一括投入します。
- **来歴の厳格分離**: コンパイラ・AST・リンタ出力は `static_analysis`、LLM 直接読解は `llm_candidate`（競合時は `--candidate` へ併存）、確定仕様は `specification via human_adopted` に分離します。
- **4 段階の鮮度回復**: コード変更後は `status --freshness` と `diff --impact` で影響を検出し、行ずれは `lock --relocate` で自動追従、`stale_content` は 1 件ずつ確認して `record --extends` または対象限定の `lock --rehash --anchor "rel/path:L1-L2"` を適用し、`diff v1 v2` で確認します。

## 5. 人間へ返される 4 つの判断関門（`HumanGate`）

計算や読解の途中でエンジニアリング判断・ポリシー決定が必要な局面では、`next_actions[]` の `ask_human` として次の 4 関門のいずれかが返り、SKILL は人間の確認を待ちます。

| 関門コード | 人間が確認・決定すること |
| --- | --- |
| `adopt_required_law` | 実装の慣習や仕様候補を、今後も守るべき `required invariant` として採用するか |
| `confirm_observation` | `via llm_candidate` の読解や複数候補が競合している箇所のうち、どれを確定事実とするか |
| `review_constraints_or_scope` | 解なし（`refuted`）や計算上限・有界検査限界到達時に、どの保存ルール・許容変更範囲・上限値を見直すか |
| `choose_among_solutions` | 複数の有効候補解（`#0, #1, ...`）や最小変更範囲・追加観測計画のどれを採用するか |

## 次に読むページ

- [クイックスタート（最初の15分）](../quickstart/) — バイナリ確認から billing デモの完走まで
- [アーキテクチャ：Unified DSL と SHIGURE エンジン](../architecture/) — 三層分離と 7 プリミティブの全体像
- [TLA+ 双方向連携](../docs/tla/) — `archsig-observe` を使った TLC モデル検査との往復手順
- [実践ユースケース](../docs/use-cases/) — 6 本の SKILL を活用した具体的な実践手順
