# ArchSig 公開用語集（Terminology）

この文書は、ArchSig のドキュメント・README・同梱 SKILL・CLI のテキスト出力・QA やレビューの報告で使う語彙の基準を定める。
リポジトリ全体の語彙基準である [語彙ルール](../workflow/vocabulary.md) を前提とし、ArchSig 領域で **「一般的なソフトウェアエンジニアリング用語でも、標準的な数学用語でもない独自造語」** を外向け文書へ持ち込まないための言い換えと使い分けを一元管理する。

> **適用範囲と段階分離**
> - **段階 A（本規約の即時適用範囲）**: 外向け文書（`tools/archsig/README.md`、`tools/archsig/manual/`、`docs/tool/`）、同梱 SKILL（`tools/archsig/skills/`）、CLI の説明文（ヘルプ・テキスト出力・メッセージ）、および QA・レビュー・PR の報告文章。v0.6.x（現行 v0.6.1、プロトコル仕様 `archsig/0.6.0`）の統一 DSL・16 コマンド・`archsig.response/1` 識別子と本規約の標準表現を対応表で結びつける。
> - **段階 B（別検討）**: 一部の内部実装名・証跡サブキーの将来整理は、互換性を考慮して別タスクで扱う。

---

## 1. 語彙の 3 原則

ArchSig の説明・手順・報告で使ってよい語は、次の 3 分類に限る。

1. **一般的なソフトウェアエンジニアリング用語（外向けの主語）**
   - ソフトウェア開発で広く使われ、説明なしで通じる標準語を第一選択にする（例: スキーマ、スナップショット、設計ルール、制約、差分、影響範囲、競合、トリアージ、鮮度チェック、再検証）。
2. **標準的な数学用語（高度な解析・理論対応に限定）**
   - 数学の教科書や文献で通用する標準語（例: イデアル、商環、Gröbner 基底、syzygy、コホモロジー、Smith normal form、三値論理、極小衝突集合 MUS）は、計算エンジンの詳細・理論対応・高度な解析リファレンスで使ってよい。初出では「何の判定に使うか」を 1 句添える。
3. **ArchSig 固有の最小核概念（第 2 節の 6 語に限定）**
   - ツール固有の概念語は、第 2 節に定める最小セットだけを使う。新しい独自造語を勝手に増やさない。

**外向け文書で使わない語（第 4 類）**:
- エンジニア用語でも標準数学用語でもない中間造語や直訳語（例: 無効化錐、改訂スパン、出現同定、部分提示、補完空間、点域、沈黙規律、多源候補）。
- 開発史や研究ノート由来の内部区分・記号（例: `Observed` 系 vs `SHIGURE` 系、`G-139〜G-142`、`Phase 2〜10`、`W1/W3/H4/P6c`、`Condition C0–C6`、`SAGA 符号`、`Atlas`）。

---

## 2. ArchSig 固有の最小核概念（6 語）

ArchSig の外向け説明で残す固有語は、次の 6 語（ツール名・計算エンジン名・基本入力の 4 語）に絞る。初出時は右欄の一般的な開発用語を並記する。

| 固有語 | 一般的な開発用語での言い換え | 1 行定義 |
| --- | --- | --- |
| **ArchSig** | アーキテクチャ検証 CLI | SHIGURE エンジンを搭載した CLI ツール。設計ルールとコードの観測事実を照合・計算し、整合性確認・修正案探索・影響範囲分析を行う。 |
| **SHIGURE エンジン** | 代数・制約ソルバエンジン | SHIGURE（スキームやスタックを取り入れた最新版 AAT）の Rust 実装。修正パラメータ求解・競合トリアージ・同値性解析・段階移行検証などを担当する。 |
| **Atom 定義** | スキーマ（語彙定義） | コードから何をどの型で観測するかを定める共通スキーマ宣言（統一 DSL `*.atoms`）。 |
| **Atom** | 観測事実（ファクト） | 1 行目起算の行範囲アンカー（`@ "rel/path:L1-L2"`）と取得手段を伴う、コードに関する 1 件の事実データ（バイト範囲と抜粋ダイジェストは `archsig.lock` が自動管理）。 |
| **ArchMap** | 観測データ（スナップショット） | 対象コードから集めた観測事実（Atom）・`candidate`・`interpretation`・`trace` を記録する統一 DSL ファイル（`*.archmap`）。 |
| **Law** | 設計ルール（制約・許容変更） | コードが守るべき不変条件（`invariant`）・操作・許容変更・対応関係・段階移行を宣言する統一 DSL ファイル（`*.law`）。 |

> **`SHIGURE` と `SHIGURE エンジン` の使い分け**: 理論そのものを指すときは **SHIGURE**、ArchSig に搭載された Rust 実装（計算エンジン）を指すときは **SHIGURE エンジン**（例: 「SHIGURE エンジン」「SHIGURE 計算上限」）と呼び分ける。また、個別の機能やユーザーの目的を説明するときは「SHIGURE 系」とひとくくりにせず、目的名（修復案探索、競合トリアージ、同値性解析など）を主語にする。

全体像（一般的な開発用語での 4 要素）:

```text
スキーマ（*.atoms）＋ 設計ルール（*.law）＋ 観測データ（*.archmap）＋ ワークスペース/ロック（archsig.workspace / archsig.lock）
    ── CLI コマンド（verify / solve / compose / triage / plan-obs / diff / tla）──>
    archsig.response/1 判定結果（established / refuted / undetermined + handle / locations[]）
```

---

## 3. 「由来」の 3 分離ルール

従来は性質の異なる 3 つの分類がすべて「由来」と呼ばれて混線していた。以後は次の 3 語へ明確に分離する。

| 分類軸 | 外向けの標準表現 | 値（現行識別子）と意味 |
| --- | --- | --- |
| **1. ルールの根拠区分** | **ルールの根拠**（仕様 / 設計規約 / 実装のふるまい） | その Law がどこから来たか（API 仕様・要求文書 / 明示された設計規約 / 実装の動作）。 |
| **2. 事実のステータス** | **事実の区分**（`Origin.mode`） | `observed`（実装コードから観測した事実）/ `proposed`（未検証の提案・仮説）/ `specification`（仕様書側の記述）。 |
| **3. 事実の取得手段** | **取得手段**（`Origin.kind` / `--via`） | `static_analysis`（静的解析）/ `runtime_observation`（実行観測）/ `llm_candidate`（LLM 読解候補）/ `human_adopted`（人間が採用確定）。 |

---

## 4. 独自造語・内部コードネームの言い換え表

外向け文書・同梱 SKILL・QA やレビューの報告では左列の表現を使わず、中央の標準表現を使う。CLI や DSL・JSON の実体を示す必要がある場合のみ、右列の v0.6.1 現行識別子をコードスパンで併記する。

| 使わない表現（独自造語・内部名） | 外向けの標準表現（一般的な開発用語） | v0.6.1 現行識別子 | 補足 |
| --- | --- | --- | --- |
| `Observed 系` vs `SHIGURE 系` | **基本チェック・修復** vs **SHIGURE エンジンによる高度解析**（原則は利用目的で呼ぶ） | `verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff`（統一 IR による自動選択） | エンジン名としての `SHIGURE エンジン` は第 2 節の核概念として許可。開発時期の 2 分割や内部バックエンド名で案内しない。 |
| `reading`（旧キーワード） | **ルールモジュール** | `law <Name> using <Schema> { ... }` | `*.law` ファイル内で 7 つの設計ルールプリミティブをまとめる名前空間単位。 |
| `SilenceReason` / 沈黙規律 | **判定不能理由**（`undetermined` の理由コード） | `UndeterminedCode`, `findings[].code`（26 種） | 「沈黙」は [語彙ルール](../workflow/vocabulary.md) でも禁止語。 |
| `ShigureLimits`（地の文） | **SHIGURE 計算上限**（リソース上限） | `--limit KEY=N`, `limit KEY = N;`（`archsig.workspace`） | SHIGURE エンジンの打ち切り条件・予算上限を指す。 |
| `自動 lowering` | **SHIGURE 向け自動変換** | （統一 IR コンパイラ内部動作） | 通常ルールをソルバ入力へ自動変換する処理。 |
| `無効化錐` | **影響範囲**（再確認が必要な範囲） | `archsig diff --impact`, `impacted_law_decl` | コード変更で結果が変わりうるスナップショット・設計ルール宣言の集合。 |
| `改訂スパン` | **変更前後の差分比較** | `archsig diff <snap1> <snap2>`, `archsig diff <snap> --on <h>` | 変更前後のスナップショット比較、または候補適用結果との比較。 |
| `出現同定` | **同値性・別名解析** | `archsig triage --aliases` | 異なる表現や記号を同じものとして扱えるか・分けるべきかの判定。 |
| `部分提示` | **未観測値を含む部分評価** | `archsig verify`（`missing_slots` 含む部分判定） | 一部の値が未確認のまま、確定できる範囲と不足項目を求める計算。 |
| `多源候補` / `多源トリアージ` | **複数情報源の競合候補** / **競合の確認優先度付け** | `candidate`, `archsig triage`, `minimal_conflict_sets` | 静的解析・LLM・仕様書など複数ソースの食い違いを優先順位付けする。 |
| `最小由来支持` | **最小の根拠セット**（結論を支える最小の事実集合） | `minimal_support`（`candidates[]` 内） | どの候補・事実を確認すれば結論が確定するかの最小集合。 |
| `補完空間` | **未観測値の候補空間** | `completions`, `plan-obs --from` | 未確認スロットに入りうる値の組合せ全体。 |
| `点域` | **係数ドメイン**（解の探索範囲） | `Z` / `Q` / `Fp(p)`、`--rational-relax` | 解をどの数域（整数・有理数・素体）で扱うかの指定。 |
| `空性 witness` | **解なしの検算証拠** | `empty_witness` | 条件を満たす解が存在しないことを機械検証した証拠データ。 |
| `reobserve`（旧コマンド名） | **変更後の再検証**（再記録と差分比較） | `archsig record --snapshot v2 --extends v1` + `archsig diff v1 v2` | 変更前後のスナップショットで検証結果を比較する。 |
| `law-fibers`（旧コマンド名） | **公開境界とルール判定の対応検査** | `archsig plan-obs --check-fibers` | 同じ公開情報なのにルール判定が割れる反例対がないか調べるコマンド。 |
| `mathematical_model_reevaluation`（地の文） | **モデル上の検算** | `proof_scope.scope_kind = "exact_algebraic_model"`, `proof_scope.reevaluation_verified` | 数学モデル上の独立再計算であり、実コードの動作確認ではない。 |
| `established` / `refuted` / `undetermined`（日本語説明時） | **成立** / **反証（違反検出）** / **判定不能（未決）** | `established` / `refuted` / `undetermined` | 状態コード自体は英語識別子としてそのまま引用可。 |

---

## 5. コマンドと計算目的のマップ（v0.6.1 現行 16 コマンド体系）

### 5.1 現行 16 サブコマンド一覧

| 区分 | コマンド | 説明 |
| --- | --- | --- |
| 初期化・整形 | `archsig init` | `archsig.workspace` と `schemas/` / `laws/` / `maps/` ディレクトリを生成する |
| 初期化・整形 | `archsig fmt` | 統一 DSL（`.workspace`/`.atoms`/`.law`/`.archmap`/`.lock`）を正規整形・検査する |
| 鮮度・記録 | `archsig lock` | `archsig.lock` を検査・追従・承認付き再ハッシュする（`--check` / `--relocate` / `--rehash --anchor`） |
| 鮮度・記録 | `archsig record` | `.archmap` と `archsig.lock` を排他ロック下で原子的に更新する（単発・`--batch`・`--extends`・`--candidate`・`--on`・`--adopt`） |
| 鮮度・記録 | `archsig status` | 静的検証・IR ダイジェスト・未観測項目・`archsig.lock` の鮮度を報告する（`--freshness`） |
| 計算 | `archsig verify` | ルール検証（`--include-optional` 含む）・`view` 評価・部分評価・増分再検証・全語安全検査・閉境界不能性を判定する |
| 計算 | `archsig solve` | 修復解探索（`--each-violating` 含む）・最小変更範囲・多目的最適化・不能診断・将来要求耐性を計算する |
| 計算 | `archsig compose` | 分担モデル統合（`--assemble`）・複数 PR 統合（`--merge`）・可視性補完（`--visibility`）・内部置換（`--internal-replace`）・段階移行（`--migrate`）・読解比較（`--compare-reading`）を行う |
| 計算 | `archsig triage` | 複数情報源の競合優先度付け・複数観測者比較（`--compare`）・文脈別名同値性（`--aliases`）を解析する |
| 計算 | `archsig plan-obs` | 未観測補完計画（`--from`）・多解釈適応計画（`--interpretation`）・線形実現復元（`--from-trace`）・公開境界十分性検査（`--check-fibers`）・Law 駆動テスト設計（`--test-cases` / `--coverage`）を行う |
| 計算 | `archsig diff` | 変更ファイル／Unified Diff からの影響範囲抽出（`--impact`, `--changed`, `--changed-diff`）とスナップショット／候補間の差分比較を行う |
| 参照・検査 | `archsig show` | 保存済みハンドル（`h_...#0`）の候補・割当・`evidence` を表示する |
| 参照・検査 | `archsig explain` | 保存済みハンドルの判定根拠（観測事実・適用範囲・バックエンド・再評価検算・`ir_sync`）をオフライン照会する |
| 外部モデル検査連携 | `archsig tla` | ガード付き操作の TLA+ 仕様導出（`tla export`）と TLC ログ還流（`tla ingest`）を行う |
| 情報 | `archsig version` | バイナリ版数・出力形式（`archsig.response/1`）・仕様版（`archsig/0.6.0`）を表示する |
| 情報 | `archsig help` | コマンドとグローバルオプションの一覧・ヘルプを表示する |

### 5.2 利用目的別の 6 計算コマンド＋`tla`（自動バックエンド選択）

利用者はソルバ内部の問い識別子を意識せず、次の 6 つの利用目的に応じてコマンドを選ぶだけで、統一 IR から適切な検証・代数計算・探索手法が自動選択される。

| 利用目的 | 主コマンドと主要オプション | 返却される主な結果・証拠 |
| --- | --- | --- |
| **1. ルール検査・部分評価・全語安全性** | `archsig verify`（`--include-optional`, `--from-diff`, `--eval`, `--all-words`, `--closed-scope`, `--on`） | 成立 / 反証（1 行目起算 `locations[]`） / `missing_slots[]`、非ブロッキング `optional` 警告、安定語長 |
| **2. 修復候補探索・最適化・診断・将来耐性** | `archsig solve`（`--change`, `--each-violating`, `--optimize`, `--diagnose`, `--why-not`, `--future-req`, `--rational-relax`） | 複数候補解（`h#0, h#1, ...`）、パレート境界、素数冪障害、`empty_witness` |
| **3. 複数情報源の競合トリアージ・別名解析** | `archsig triage`（`--compare`, `--aliases`, `--correspondence`）＋ `record --adopt` | 極小衝突集合（MUS）、確認優先順位（`high_llm_candidate` 等）、判定反転スロット、`human_adopted` 昇格、別名同値類 |
| **4. チーム分担統合・複数 PR 統合・内部置換・段階移行** | `archsig compose`（`--assemble`, `--merge`, `--visibility`, `--internal-replace`, `--migrate`, `--compare-reading`） | 統合モデル、競合／橋渡し計画、最小追加公開境界、非等価置換反例 |
| **5. 追加観測計画・多解釈・トレース復元・QA テスト設計** | `archsig plan-obs`（`--from`, `--interpretation`, `--from-trace`, `--check-fibers`, `--test-cases`, `--coverage`） | 不足スロット計画、適応的決定木、最小線形実現、公開境界分離反例、Law 駆動テスト仕様 |
| **6. 変更影響分析・再検証差分** | `archsig diff`（`--impact`, `--changed`, `--changed-diff`, `<s1> <s2>`, `<s1> --on <h>`） | 影響を受ける設計ルール宣言（`impacted_law_decl`）、改善・退行・SNF 再利用 |
| **7. ガード付き状態遷移の有界モデル検査連携** | `archsig tla export` / `archsig tla ingest` | `.tla`/`.cfg`/`tla-mapping.json`、反例・デッドロック・境界超過還流、`TlcCheckRecord` |

---

## 6. 数学用語と研究内部記号の隔離ルール

### 6.1 標準的な数学用語の出し方
- **入口（README 冒頭・クイックスタート・QA 要約）**: 原則として一般的な開発用語だけを使い、専門的な数学用語を出さない。
- **詳細リファレンス・高度な解析節**: 標準的な数学用語（`ideal`, `Gröbner`, `syzygy`, `cohomology`, `Artin`, `Chevalley`, `SNF`, `Kleene`, `MUS` 等）を使ってよい。ただし初出時に **「ソフトウェア検証上なにを判定する機能か」** を 1 句添える。

### 6.2 外向け文書から隔離する研究内部記号・開発史ラベル
次の記号・名称は、理論本文（`docs/aat/`）や開発者向けの理論対応メモに限定し、`tools/archsig/README.md`・同梱 SKILL・QA やレビューの報告には直接書かない。

- 研究目標番号・章番号の直書き: `G-139〜G-142`、`AAT 第17〜19章`、`Theorem 19.x`、`Prop 17.x`（必要な場合は脚注または理論対応リンクに逃がす）
- 開発フェーズ番号: `Phase 2`〜`Phase 10`、`AC1`〜`AC7`（文書はステートレスに保ち、機能名で記述する）
- テストフィクスチャ固有の内部記号: `W1〜W6`、`H1〜H12`、`P6c` / `P6d` / `P51` / `P52` / `P53`、`D1`、`Condition C0–C6`、`SAGA 符号`、`Atlas`（README の実行例は、何を検証する例かを平易な言葉で説明する）

---

## 7. 報告・PR 本文・QA 引き渡しの記述ルール

QA 結果・完了報告・PR 本文・レビュー要約など、**判断や確認を求める文書や GitHub コメント**では、次を必須とする。

1. **冒頭に平易な言葉で 3〜5 行の要約を置く**
   - 「何を対象に何をして」「何が見つかり」「何が問題・未決で」「何を決めてほしいか」を、独自用語・記号なしで最初に書く。見出しは通常の「概要」「要約」を使い、「（人間向け）」のような括弧書きは付けない。
2. **未定義の略号・記号を表に単独で置かない**
   - `M/P/Miss`、`V/Inv/Unk`、`C-I15`、`F-04`、`QA-11-r2` のような記号だけを並べない。表の列名や値は「完全一致 / 部分一致 / 見落とし」「妥当 / 誤判定 / 未確認」など日本語の平易なラベルで書く。
3. **評価指標には必ず「定義」と「具体例 1 件」を添える**
   - `Recall` / `Precision` や「厳格 / 緩和」を使う場合は、**何を分母にして何を正解と数えたか**を 1 文で明記し、完全一致・部分一致・見落とし・誤判定の具体例をそれぞれ 1 件以上本文に含める。
4. **判断材料をローカルの一時ファイルへ隠さない**
   - 受入判定に直接必要な内容（検出した不具合・見落とした仕様・誤判定の中身・改善案の要点）は、ローカルの `scratch/` だけに置かず、Issue や報告本文に平易な言葉で要約する。

---

## 関連文書

- [語彙ルール（リポジトリ横断）](../workflow/vocabulary.md)
- [Tooling 編集ガイドライン](guideline.md)
- [ArchSig v0.6.x I/O 仕様（`archsig/0.6.0`）](archsig_v0_6_0_io/README.md)
- [ArchSig v0.6.1 実装 README](../../tools/archsig/README.md)
- [同梱観測 SKILL](../../tools/archsig/skills/archsig-observe/SKILL.md)
- [基礎概念（AGENTS.md）](../../AGENTS.md#基礎概念)
