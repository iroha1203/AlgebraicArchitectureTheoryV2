---json
{
  "layout": "blog-post.njk",
  "lang": "ja",
  "articleTitle": "ArchSig v0.6.0 をリリースしました — 守りたい性質を「計算可能」にする新しいツール",
  "title": "ArchSig v0.6.0 をリリースしました — 守りたい性質を「計算可能」にする新しいツール | iroha1203.dev",
  "description": "守りたい性質を Law として記述し、言語に依存せず検証・観測計画・最小修復・複数 PR 合流までを SHIGURE エンジンで一貫計算する Rust 製 CLI「ArchSig v0.6.0」のリリース記事。",
  "dateStr": "2026-12-12",
  "tags": [
    "ArchSig",
    "リリース",
    "SHIGURE"
  ],
  "cover": "/assets/outreach/archsig_v060_cover.jpg",
  "ogImage": "/assets/outreach/archsig_v060_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 127,
  "relatedPapers": [
    "shigure"
  ],
  "series": "archsig-advent-2026",
  "seriesOrder": 1,
  "seriesLabel": "ArchSig アドカレ Day 1",
  "hashnodeUrl": "https://blog.iroha1203.dev/announcing-archsig-v0-6-0"
}
---

本日、**ArchSig v0.6.0** をリリースしました！

**ArchSig** は、ソースコードで **「守りたい性質」** を **Law（設計ルール）** としてコード化し、言語に依存せず検証・観測計画・修復・複数 PR 合流までを一貫して計算する Rust 製 CLI ツールです。

---

## 1. ビジョン：ArchSig が提案する、これからの開発スタイル

AI がコードを書く速度は、すでに人間の読解速度を超えました。開発のボトルネックは **「どう書くか」から「守りたい性質を壊していないか確かめること」** へ移っています。

人間がすべての差分を精読するのは限界です。かといって、整合性の検証まで LLM の推測に丸投げすると、見落としや複数 PR の隠れた衝突を止められません。

ArchSig が提案するのは、**「読解と実装は AI と静的解析へ、設計の計算は数学エンジンへ」** という新しい開発スタイルです。

1. **「守りたい性質」をコード化する** — 仕様・規約・ルールを言語非依存の **Law** として同じ土台に書く。
2. **読解と計算を分業する** — コードの読み解きは LLM と静的解析、整合性・修復・合流の判定は **SHIGURE エンジン** が担う。
3. **変える前に「計算して確かめる」** — 建築に構造力学があるように、ソフトウェア設計も勘ではなく計算で確かめる。

しかも、数学や専用記法をゼロから手書きする必要はありません。手元の PRD 1 枚から気軽に始められます。

---

## 2. 全体構成図で見る ArchSig v0.6.0

ArchSig v0.6.0 の全体アーキテクチャは次の通りです。

![ArchSig v0.6.0 全体構成図](../../../../assets/outreach/archsig_v060_architecture_ja.png)

ユーザー・ソースコード・既存静的解析から集めた事実を、AI エージェント（同梱 6 SKILL 群）または CLI で **統一 DSL** へ記録します。ArchSig CLI はそれを検査したうえで **SHIGURE エンジン** で計算し、同じ入力なら必ず同じ結果になる 3 値判定（成立・反証・判定不能）と検算できる根拠データ（`evidence`）、次にやるべきこと（`next_actions`）を返します。並行処理やデッドロックを調べたいときは、後段の TLA+（TLC）とも双方向で連携できます。

ArchSig を理解するうえで押さえる概念は、次の **6 つ** です。

| 固有語 | 一般的な開発用語 | 役割 |
| --- | --- | --- |
| **ArchSig** | アーキテクチャ検証 CLI | SHIGURE エンジンを搭載した Rust 製単一バイナリ CLI |
| **SHIGURE エンジン** | 代数・制約ソルバエンジン | 最新版 AAT（SHIGURE）の Rust 実装。検証・修復・統合・観測計画などを厳密に計算する核 |
| **Atom 定義**（`*.atoms`） | スキーマ | コード実体から独立した共通の型・項目・所有関係・対応関係の宣言 |
| **Atom** | 観測事実（ファクト） | 実ファイルの 1-based 行範囲と取得手段を伴う、コードに関する 1 件の事実 |
| **ArchMap**（`*.archmap`） | 観測データ | 確定事実・競合候補・解釈分岐・トレースをまとめたスナップショット |
| **Law**（`*.law`） | 設計ルール | 守りたい性質（不変条件・操作・許容変更・対応関係・段階移行など）の宣言 |

---

## 3. 最大の目玉：SHIGURE エンジン — アーキテクチャの「幾何」を計算する

v0.6.0 最大の目玉は、守りたい性質（Law）とコードの観測事実（Atom）から **ソフトウェアアーキテクチャの幾何（対象・対応・局所構造・解空間）** を立ち上げ、その上ですべての問いを統一的に計算する **SHIGURE エンジン** です。

従来の検証ツールの多くは、コードに対して「○（合格）／×（違反）」を返すチェッカーにとどまります。しかし、アーキテクチャを幾何として捉えると、まったく別の景色が開けます。

- **解空間の構造を計算する**: ルールを満たす修正案はどこに、どのくらいの自由度で存在するのか。
- **直せない理由（障害）を突き止める**: なぜ今の変更範囲では直せないのか。たとえば、小数なら解けるのにワーカー数のような整数（`Z`）では絶対に解が存在しない、といった構造的な詰まりまで見抜けます。
- **部分ごとの変更を全体へ貼り合わせる**: チームや PR ごとに進めた局所的な変更を、守りたい性質を壊さずに合流できるか。合流を阻む原因は何か。
- **結論を出すための最小観測を計算する**: コード全体をまだ読んでいなくても、どの事実を追加で確認すれば結論が確定するのか。

### 『Rising Sea』論文からの到達点：SHIGURE

この SHIGURE エンジンの土台になっているのが、基礎論文[『Rising Sea』](https://arxiv.org/abs/2609.27638v1)などで積み上げてきた **代数的アーキテクチャ論（AAT）の最新版「SHIGURE」** です。

SHIGURE は、スキームやスタックといった現代代数幾何の枠組みを、ソフトウェアアーキテクチャの数学的土台として組み直した理論体系です。スキームやスタックを取り入れたのは比喩ではありません。整数制約、部分観測、複数解釈の並立、複数サービス間の貼り合わせといった実務の複雑さを、幾何の言葉で正面から計算するためです。

これまで理論の構築と Lean での形式化・証明を積み上げてきましたが、v0.6.0 でついにその一般理論を **日々の開発現場で叩ける高速な Rust 計算エンジン** として仕上げました。

---

## 4. ArchSig v0.6.0 の「8 つの売り」

ここからは、ArchSig v0.6.0 が現場で効く 8 つの特徴をまとめて紹介します。明日以降のアドベントカレンダー各記事で、それぞれを深掘りしていきます。

### ① プログラミング言語・フレームワークに一切依存しない
ArchSig はあえて特定言語のパーサや AST 解析器を内蔵していません。「コードからの観測（既存静的解析＋LLM 読解）」と「計算核（SHIGURE エンジン）」を明確に分離しています。

そのため、TypeScript・Python・Go・Rust などが混在するモノレポや、複数言語のマイクロサービスをまたぐ整合性チェックでも、**まったく同じスキーマ（`*.atoms`）と Law（`*.law`）で一貫して解析** できます。新しい言語やフレームワークが登場しても、パーサ対応を待つ必要はありません。

### ② LLM によるコードの意味読解で、静的解析では取れない意味論を扱える
従来の静的解析ツールは構文や型、呼び出し関係といった機械的な構造は正確に取れますが、コードに込められた業務意図・使用文脈・暗黙の前提までは読み取れません。

ArchSig は、コンパイラや型チェッカの機械確定事実（`static_analysis`）だけでなく、**LLM がコードを読み解いて得た意味論（`llm_candidate`）も取得手段を明確に区別したまま観測データへ取り込めます**。だからこそ、静的解析だけでは手が届かない業務仕様や設計意図まで、SHIGURE エンジンの厳密計算に乗せることができます。

### ③ Rust 製単一バイナリ CLI（外部ランタイム不要・高速・クロスコンパイル）
Python・Node.js・Java のような外部ランタイムは不要です。単一バイナリで高速に動き、macOS（universal）・Linux（x86_64 / arm64）・Windows（x86_64）の 4 プラットフォーム向けアーカイブを配布しています。

標準では機械処理しやすい 1 行 JSON（`archsig.response/1`）を出力し、`-H` を付ければ人間向けの要約を表示します。ローカル端末・CI・AI エージェントのどこからでも同じ感覚で使えます。

### ④ ソースコードを唯一の基準（SSOT）にし、モデルとのズレを抑える
従来の形式手法で大きな壁になってきたのが、「形式モデルを書いた直後は合っていても、コードが更新されるうちに古くなって実コードとズレていく」問題です。

ArchSig では、現在の実装の基準（Single Source of Truth）を **ソースコードそのもの** に置きます。すべての観測事実（Atom）に実ファイルの行範囲（`@ "rel/path:L1-L2"`）を紐づけ、`archsig.lock` がハッシュと鮮度を自動管理します。編集で行番号だけずれた箇所は自動で安全に追従し、中身が変わった箇所は影響を受けるルールだけを絞り込んで再確認できます。

### ⑤ コード全体を読まずに進められる観測支援
大規模なコードベースや仕様書のないレガシーコードを前にしたとき、「まず全部読んでモデル化する」のは現実的ではありません。

ArchSig は調べ終わっていない項目が残ったままでも、わかっている範囲だけで判定できます。結論が出ない場合は **「次にどこを確認すれば結論が確定するか」を最小限で計算** します。さらに、複数の解釈を切り分ける確認計画、公開 API だけで判定が一意に決まるかの検査、入出力ログからのモデル復元まで、観測そのものを計算で支援します。

### ⑥ AI ネイティブ設計 ＆ 同梱 6 SKILL 群（入口は PRD 1 枚から気軽に）
ArchSig は AI エージェントと組んで使うことを前提に設計しています。出力の `next_actions` に従ってエージェントが自律的に追加観測や再検証を回し、大事な設計判断だけ人間に確認します。

リリースアーカイブには、目的別の **同梱 6 SKILL 群** が最初から入っています。

- **`archsig-help`**: 読み取り専用ガイド。「何から始めるか」を相談すると最適な SKILL・コマンド列を提案。
- **`archsig-spec-check`**: PRD・仕様書・設計規約・コーディングルールに対する適合チェック。
- **`archsig-diff-check`**: PR やローカル差分の適合・影響チェック。
- **`archsig-design-explore`**: 修復案・設計比較・将来要求への耐性・段階移行の探索。
- **`archsig-visualize`**: コード構造（Layer 1）と幾何（Layer 2+）をセットで対話的な HTML に可視化。
- **`archsig-observe`**: 大規模構築や TLA+ 連携を含む全 16 コマンド対応の統合 SKILL。

最初から数学や DSL を手書きする必要はなく、手元の PRD 1 枚とリポジトリを AI エージェントへ渡すだけで始められます。

### ⑦ 単体完結 ＆ 既存手法（静的解析・TLA+）を繋ぐハブ構成
ArchSig は単体バイナリだけで完結する一方、既存ツールと分業して協調するハブとしても使えます。

- **前段（静的解析・LLM 読解との協調）**: 型チェッカや Linter の事実（`static_analysis`）と、LLM の読解結果（`llm_candidate`）や仕様書（`specification`）を区別して取り込み、食い違いがあれば矛盾を生む最小の原因セットと人間が確認すべき優先順位を計算します。
- **後段（TLA+ / TLC との双方向連携）**: 並行処理の競合やデッドロックのように状態遷移を網羅的に調べたい性質は、TLA+ 仕様（`.tla` / `.cfg`）を自動出力し、TLC の通過結果や反例を根拠付きのまま取り戻せます。TLA+ を手書きして二重管理する必要がありません。

### ⑧ 検証で終わらず「次の仕事」まで計算する全 16 コマンド
問題を見つけて終わりではなく、**「どう直すか」「複数 PR をどう合流させるか」「公開 API を保ったまま内部を差し替えられるか」** まで同じ計算体系で繋がります。ルール検査・観測計画・修復探索と設計比較・複数 PR 合流や段階移行・競合の優先順位付け・変更影響と差分比較・鮮度管理や TLA+ 連携まで、全 16 コマンドが一貫して連携します。各コマンドの詳しい活用法は、Day 5 以降の実践記事で順に紹介します。

---

## 5. 表現力の核：言語非依存の「統一 DSL」

ArchSig v0.6.0 では、すべての入力を同じ文法と型ルールで書ける **統一 DSL** にまとめました。

- `archsig.workspace`: ワークスペース構成（ルート・参照するスキーマ／Law／ArchMap・計算上限）
- `*.atoms`: **Atom 定義**（スキーマ）
- `*.law`: **Law**（守りたい性質と許容変更）
- `*.archmap`: **ArchMap**（観測データ・競合候補・解釈分岐・トレース）
- `archsig.lock`: CLI が自動管理する鮮度ロック（バイト範囲・抜粋ハッシュ）

### 書ける性質なら何でもコード化できる表現力
統一 DSL は、丸め誤差のない数値型（整数 `Z`・有理数 `Q`・素体 `Fp`）、代数的データ型（`data`）、集合（`Set`）・マップ（`Map`）、参照（`Ref`）・所有関係（`Owned`）、有向辺（`arrow`）、全称・存在量化子（`forall` / `exists`）、条件分岐（`match` / `when`）を備えています。

Law は `view`・`expose`・`invariant`・`operation`・`change`・`correspondence`・`migration` の 7 プリミティブで構成され、業務不変条件から公開境界・許容変更・サービス間対応・段階移行までを一つの文法で書けます。また、実装から観測した事実・仕様書の記述・仮説という **事実の区分** と、静的解析・LLM 読解・人間確定といった **取得手段** を分けて記録するため、信頼性の異なる情報が混ざりません。

---

## 6. 「計算可能」を体感するデモ

「アーキテクチャが幾何・代数で計算可能である」とはどういう体験か、**ゲームのミッション設計におけるデータ構造変更** を題材に見てみます。

![題材：ゲームのミッション設計とデータ構造の作り直し](../../../../assets/outreach/archsig_v060_mission_setup_ja.png)

### シナリオ：ミッションボードと進捗データの作り直し

あるゲームのミッション機能（`MissionBoard`）で、シーズン更新に合わせてデータ構造を作り直す場面を考えます。ここで守りたいことは大きく 2 つあります。

1. **ミッションの解放順と報酬ルールを守る**
   - ミッションには `Tutorial` → `Main` → `Daily` → `Boss` という進行順があり、「前のミッションをクリアすると次が開く」というつながり（依存関係）を持ちます。
   - 「ボスを倒さないとチュートリアルが開かない」といった逆転（詰み）を防ぎ、すべてのミッションが最新のボード版数に属していて、報酬ポイントもカテゴリごとの上限を超えないようにします。
2. **ゲームクライアント向け API を変えずに、進捗データの持ち方を変える**
   - これまでプレイヤーの進捗は「累計ポイント（`legacy_counter`）」としてそのまま保存していました。
   - これをシーズン更新で「2 ポイント刻みのマイルストーン段階（`milestone_step`）」で保存する形へ変えたいのですが、クライアントへ返す API（受け取り済み報酬 `claimed_reward` と残り枠 `remaining_quota`）の仕様は変えられません。

これを統一 DSL（`schemas/mission.atoms` と `laws/mission.law`）で次のように書きます。

```text
// schemas/mission.atoms
// コードやデータから「何をどの型で観測するか」を宣言するスキーマ
schema MissionSchema version 1 {
  // ミッションの進行カテゴリ（代数的データ型）
  data Tier "mission progression tier" {
    Tutorial "onboarding mission";
    Main "main story mission";
    Daily "repeatable daily mission";
    Boss "endgame boss mission";
  }

  // シーズン全体のミッションボード
  entity MissionBoard "season mission board" {
    schema_rev: Z "data structure revision";
    missions: Set<Owned<Mission, self>> "owned mission definitions"; // ボードが所有するミッション集合
    active_flags: Set<Text> "enabled feature flags";
    max_reward: Map<Tier, Z> "reward ceiling per tier";              // カテゴリ別の報酬上限マップ
  }

  // 個々のミッション（MissionBoard に所有される）
  entity Mission owned by board: MissionBoard "single mission entry" {
    tier: Tier "progression tier";
    reward: Z "reward points";
    host: Ref<MissionBoard> "owning board reference"; // 親ボードへの参照
  }

  // ミッション間の解放依存（from をクリアすると to が開く有向辺）
  arrow Prerequisite owned by board: MissionBoard "directed unlock dependency" {
    from: Mission;
    to: Mission;
  }

  // プレイヤー進捗の保存データ（公開 API 項目と、新旧の内部保存フィールド）
  entity ProgressRecord "player progress storage layout" {
    claimed_reward: Q "public API: claimed reward points";   // 公開 API: 受け取り済み報酬
    remaining_quota: Q "public API: remaining season quota"; // 公開 API: 残り枠
    legacy_counter: Q "old internal layout: flat counter";   // 旧データ構造: 累計カウンタ
    milestone_step: Q "new internal layout: 2-unit milestone step"; // 新データ構造: 2 刻みの段階数
  }
}
```

```text
// laws/mission.law
// ミッションボード全体で「守りたい性質」と「許される修正」を宣言
law MissionRules using MissionSchema {
  // カテゴリを数値ランクへ変換する補助ビュー（パターンマッチ）
  view tier_rank(t: Tier): Z = match t {
    Tier.Tutorial => 0;
    Tier.Main => 1;
    Tier.Daily => 2;
    Tier.Boss => 3;
  };

  // 不変条件: ミッション依存と報酬上限が常に健全であること
  invariant required mission_integrity(b: MissionBoard) {
    // すべての解放依存について、前提のランク <= 後続のランク、かつ Boss -> Tutorial 逆転を禁止
    (forall p in owned<Prerequisite>(b).
      tier_rank(p.from.tier) <= tier_rank(p.to.tier)
      and not (p.from.tier == Tier.Boss and p.to.tier == Tier.Tutorial))
    // すべてのミッションについて、ボード版数が一致し、報酬がカテゴリ別上限以内であること
    and (forall m in b.missions.
      m.host.schema_rev == b.schema_rev
      and m.reward <= b.max_reward[m.tier])
    // 必須フラグ "core_loop" が 1 つ以上有効であること
    and (exists f in b.active_flags. f == "core_loop")
  }

  // 許容変更: カテゴリ(tier)と親ボード(host)は固定し、報酬(reward)だけ 100 へ直してよい
  change adjust_reward(m: Mission) {
    fix m.tier;
    fix m.host;
    allow m.reward = 100 cost 1;
  }
}

// 旧データ構造（LegacyLayout）のルール
law LegacyLayout using MissionSchema {
  // クライアントへ公開する API 境界（この 2 項目から見た振る舞いを変えたくない）
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  // 旧構造: 累計カウンタがそのまま受け取り済み報酬になり、残り枠と足して常に 100
  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - r.legacy_counter == 0
    and r.legacy_counter + r.remaining_quota == 100
  }
}

// 新データ構造の失敗例（MilestoneLayoutBroken: 総枠を誤って 120 にしてしまった）
law MilestoneLayoutBroken using MissionSchema {
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - 2 * r.milestone_step == 0
    and 2 * r.milestone_step + r.remaining_quota == 120
  }
}

// 新データ構造の正しい例（MilestoneLayoutValid: 2 刻み表現でも総枠 100 を保存）
law MilestoneLayoutValid using MissionSchema {
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - 2 * r.milestone_step == 0
    and 2 * r.milestone_step + r.remaining_quota == 100
  }
}
```

### 計算①：ミッション依存グラフの破綻を検出する（`verify`）

シーズン 2 のデータ更新で、`Boss` ミッション（`m_dragon`）から `Tutorial` ミッション（`m_intro`）へ向かう逆転依存が紛れ込んだスナップショット `v_bad_dep` を検証します。

```text
$ archsig verify --snapshot v_bad_dep -H
[REFUTED] verify (h_ver_c68cd66f994b) — exit 1
Summary: 1 invariant violation(s) found on snapshot `v_bad_dep`: invariant `MissionRules.mission_integrity` violated at b=@v_bad_dep/board1

Findings (1):
  1. [violation / blocking] invariant `MissionRules.mission_integrity` violated at b=@v_bad_dep/board1 (invariant_violated)
     at game/missions/season2.json:1-10 [observed / llm_candidate]
```

すべての解放依存に対する条件（`forall`）とパターンマッチ（`match`）を評価し、構造ルール違反と該当データファイルの行範囲（`game/missions/season2.json:1-10`）を即座に報告します。

### 計算②：親ボードとカテゴリを固定したまま、最小変更の修復案を探す（`solve`）

今度は `m_intro`（`Tutorial`）の報酬が上限 `100` を超えて `250` になってしまったスナップショット `v_reward_over` に対し、カテゴリ（`tier`）と親ボード（`host`）を固定したまま修復候補を探索します。

```text
$ archsig solve --change MissionRules.adjust_reward --snapshot v_reward_over -H
[ESTABLISHED] solve (h_sol_f2a0e0a0c6c0) — exit 0
Summary: MissionRules.adjust_reward: found 2 finite repair candidate(s) (unique=false, 1 minimal scope(s)); #0: m_dragon.reward=500, m_intro.reward=100

Candidates (2):
  #0: [repair] m_dragon.reward=500, m_intro.reward=100 (cost=1)
     changes: m_dragon.reward=500, m_intro.reward=100
  #1: [repair] m_dragon.reward=100, m_intro.reward=100 (cost=2)
     changes: m_dragon.reward=100, m_intro.reward=100

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1]
    2 finite repair candidates satisfy all targets; choose one
```

不要な箇所まで書き換える案（`#1`, `cost=2`）と区別し、違反している `m_intro.reward` だけを直す最小変更の案（`#0`, `cost=1`）を算出します。

### 計算③：公開 API を変えずに内部データ構造を差し替えて安全か計算する（`compose --internal-replace`）

ここからが形式手法らしい計算です。クライアント公開 API（`expose client_api`）を変えずに、内部データ構造を `LegacyLayout` から新表現へ差し替えて、外部から見た振る舞いが同じかどうかを SHIGURE エンジンに計算させます。

まず、総枠の換算を誤った新構造（`MilestoneLayoutBroken`）で試します。

```text
$ archsig compose --internal-replace \
    --expose LegacyLayout.client_api \
    --before-law LegacyLayout --after-law MilestoneLayoutBroken -H
[REFUTED] compose (h_cmp_10c0a4c7c12e) — exit 1
Summary: internal-replace `LegacyLayout` -> `MilestoneLayoutBroken`: refuted

Scope: exact_algebraic_model | backends=[open_repair] | freshness=fresh | bounded=true | verified=false
```

公開 API（`claimed_reward`, `remaining_quota`）から見える関係が旧構造と食い違うため、**`[REFUTED]`（安全な差し替えではない）** としてブロックされます。

次に、換算を正した `MilestoneLayoutValid` で再検証します。

```text
$ archsig compose --internal-replace \
    --expose LegacyLayout.client_api \
    --before-law LegacyLayout --after-law MilestoneLayoutValid -H
[ESTABLISHED] compose (h_cmp_1722ef2e3fdf) — exit 0
Summary: internal-replace `LegacyLayout` -> `MilestoneLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyLayout` and `MilestoneLayoutValid`

Scope: exact_algebraic_model | backends=[open_repair] | freshness=fresh | bounded=true | verified=true
```

内部フィールドが `legacy_counter` から `2 * milestone_step` へ変わっていても、公開 API から見える関係が一致する（`shared relations match`）ことが計算され、**`[ESTABLISHED]`** が返ります。

今回の 3 つの計算結果を 1 枚にまとめると、次のようになります。

![ゲーム・ミッション設計デモ — ArchSig の 3 つの計算](../../../../assets/outreach/archsig_v060_mission_demo_ja.png)

同じ統一 DSL と SHIGURE エンジンの上で、さらに未観測からの最小確認計画、複数 PR の合流判定、無停止の段階移行計画、TLA+ 連携へとそのまま広げられます。

---

## 7. 既存手法との比較

他の代表的なアプローチと比べたときの立ち位置は次の通りです。

| 技術 | 主な対象 | 本質（ソフトウェアを何にするか） |
| --- | --- | --- |
| **静的解析（Linter・型チェッカ）** | ソースコード | **解析可能** にする |
| **形式手法（TLA+・Alloy など）** | 形式仕様・状態遷移 | **検証可能** にする |
| **Lean 定理証明** | 数学的命題 | **証明可能** にする |
| **SHIGURE エンジン（ArchSig）** | アーキテクチャ（守りたい性質と観測） | **計算可能** にする |

ArchSig は既存ツールと共存するハブとして使えるだけでなく、次のような明確な優位性を持っています。

- **Linter / 静的解析を超える射程**: 静的解析の事実に LLM のコード読解を加えることで、構文や型だけでは取れない業務意図・使用文脈・暗黙の前提まで取り込み、言語横断で業務仕様やデータ構造の整合性を計算できます。
- **従来の形式手法より圧倒的に低い導入障壁**: 独立した形式モデルを手書きして二重管理する必要がありません。ソースコードを基準（SSOT）に保ち、同梱 SKILL で手元の PRD 1 枚から始められます。
- **「見つけて終わり」にしない一貫計算**: 違反を検出するだけでなく、修復案の探索、公開 API を保った内部構造の差し替え確認、複数 PR の合流、最小観測計画まで、一つの計算体系で次の行動まで導き出せます。

### Lean で理論を証明し、SHIGURE エンジンで現場へ届ける

なお、上の表に並べた **Lean 定理証明** と **SHIGURE エンジン** は競合するだけでなく、互いに支え合う関係にあります。

- **Lean（理論の証明）**: AAT / SHIGURE の一般定義と一般定理を形式化し、数学的な正しさを厳密に証明する。
- **SHIGURE エンジン（現場での高速計算）**: 証明された一般理論にもとづく計算アルゴリズムを Rust に実装し、ArchSig CLI として日々の開発へ届ける。

案件ごとに Lean で定理証明を書く必要はありません。一般理論の証明を一度 Lean でやり切り、その成果を計算エンジンとして何度でも使い回せるようにしているため、現場では普通の CLI コマンドとして厳密な計算と根拠データ（`evidence`）を利用できます。

---

## 8. ダウンロードと始め方（v0.6.0 リリース）

ArchSig v0.6.0 のビルド済みバイナリは、GitHub Releases からダウンロードできます。

- **リリースページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0

### 配布アーカイブ（全 4 プラットフォーム・外部ランタイム不要）

| プラットフォーム | アーカイブ |
| --- | --- |
| macOS (universal) | `archsig-v0.6.0-macos-universal.tar.gz` |
| Linux x86_64 | `archsig-v0.6.0-linux-x86_64.tar.gz` |
| Linux arm64 | `archsig-v0.6.0-linux-arm64.tar.gz` |
| Windows x86_64 | `archsig-v0.6.0-windows-x86_64.zip` |

各アーカイブは追加のインストール不要で、展開すると以下がすべて揃います。

- `bin/archsig`（Windows は `bin/archsig.exe`）
- `skills/`（AI エージェント向け同梱 6 SKILL 群＋共通リファレンス＋実践シナリオアセット）
- `manual/`（日本語・英語の利用者マニュアル全 7 章）
- `README.jp.md` / `README.md` / `WHY_ARCHSIG.jp.md` / `WHY_ARCHSIG.md` / `LICENSE`

### 始め方（2 つのルート）

1. **おすすめ：同梱 SKILL からカジュアルに始める**
   アーカイブ内の `skills/`（`skills/_shared/` と各 SKILL フォルダを同じ親ディレクトリに配置）を AI コーディングエージェントへ読み込ませます。「何から始めるか相談したい」ときは **`archsig-help`**、「手元の PRD や規約をコードが守っているか試したい」ときは **`archsig-spec-check`** から始めるのが最短です。
2. **CLI を直接試す**
   展開したディレクトリで動作確認と同梱アセットの検証（全 31 ケース）を実行できます。

```sh
./bin/archsig version
./bin/archsig help

# 同梱の実践シナリオアセット（全 31 ケース）を一時ディレクトリで一括検証
sh skills/_shared/scripts/verify-assets.sh ./bin/archsig /tmp/archsig-verify-assets
```

なお、**v0.6.x** 系列では入出力（I/O）仕様（統一 DSL・CLI 16 コマンド・`archsig.response/1` 出力形式）の互換性を維持します。

---

## 9. 全 14 日間「ArchSig アドベントカレンダー 2026」の予告

今日広く紹介した各トピックを、明日以降 13 日間かけて一つずつ深掘りしていきます！

| Day | 日付（JST） | ステージ | テーマ（予定） |
| ---: | --- | --- | --- |
| **1** | **12/12 (土)** | **リリース** | **ArchSig v0.6.0 リリース告知（本記事）** |
| 2 | 12/13 (日) | 思想・立ち位置 | AI 駆動開発と形式手法 |
| 3 | 12/14 (月) | エンジン① | SHIGURE エンジン①（数学編） |
| 4 | 12/15 (火) | エンジン② | SHIGURE エンジン②（Rust 実装編） |
| 5 | 12/16 (水) | 実践① 設計 | コードを書く前に設計を探索する |
| 6 | 12/17 (木) | 実践② 実装・検証・修復 | 1 枚の Law で実装の違反を突き止めて直す |
| 7 | 12/18 (金) | 実践③ テスト最適化 | バグを見逃さずにテストをどこまでまとめられるか |
| 8 | 12/19 (土) | 実践④ 仕様変更 | 既存設計を維持するか、設計からやり直すか |
| 9 | 12/20 (日) | 実践⑤ チーム | 「単体では通るのにマージすると壊れる」を防ぐ |
| 10 | 12/21 (月) | 実践⑥ レガシー | 仕様書のないレガシーコードに挑む（アリアドネの幾何） |
| 11 | 12/22 (火) | 実践⑦ 並行処理 | TLA+ を手書きしないモデル検査 |
| 12 | 12/23 (水) | 特別企画 | ArchSig Cup「ArchSig、実は手品も作曲もできます」 |
| 13 | 12/24 (木) | 論文 | 【新着論文解説】ArchSig 論文を徹底解説 |
| 14 | 12/25 (金) | 振り返り | 【最終日スペシャル】AAT の一年を振り返る |

明日の **Day 2** では、**「AI 駆動開発と形式手法」** をテーマに、なぜ AI 時代だからこそ数学的な計算核が必要になるのか、その思想と立ち位置をじっくり掘り下げます。

---

## おわりに

基礎論文[『Rising Sea』](https://arxiv.org/abs/2609.27638v1)のタイトルは、「上昇する海（Rising Sea）」の発想に由来しています。抽象度を一段上げて構造そのものを捉えることで、個別の難問をまるごと海に沈めてしまうという考え方です。

目の前の課題を力業で一つずつ解くのではなく、アーキテクチャの大きな構造を捉えれば、検証・修復・複数 PR の合流・データ構造の差し替えといった個別の問題は、その構造の上の局所解として同じ土台で扱えるようになります。ArchSig v0.6.0 は、その考え方を日々の開発で使える道具へ落とし込んだ最初の一歩です。

ソースコードや理論本文、Lean 形式化、利用者マニュアルはすべてリポジトリで公開しています。

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0

まずはお気に入りの AI エージェントに同梱 SKILL を渡すか、リリースアーカイブを展開して `./bin/archsig version` を叩いてみてください。使ってみた感想や「こういう守りたい性質も書ける？」といったフィードバックをいただけるととても嬉しいです。

それでは、14 日間の ArchSig アドベントカレンダー、楽しんでいきましょう！
