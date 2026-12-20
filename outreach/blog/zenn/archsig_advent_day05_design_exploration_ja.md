---
title: "【UC① 設計】コードを書く前に設計を探索する — 1 枚の Law で開発サイクルを貫く"
emoji: "🗺️"
type: "tech"
topics: ["archsig", "アーキテクチャ", "設計", "ai", "形式手法"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 5：UC① 設計）
- 想定読者: AI コーディングエージェントを使って設計・実装を進めるソフトウェアエンジニア、テックリード。数学や形式手法の事前知識は前提としない。
- 読後に届けたいもの:
  1. 設計時に書いた「守りたい性質（Law）」を書き捨てのドキュメントにせず、実装・テスト・仕様変更までずっと同じ 1 枚で貫く開発サイクルの全体像。
  2. 複数ルールが絡み合う設計案に対して、「どの制約に引っかかるか（--why-not）」「一見いけそうなのに絶対に成立しない条件（--diagnose）」「将来の仕様変更に耐える設計はどちらか（--future-req）」をコードを書く前に計算で確かめる手順。
  3. 後半「こんなこともできる」：AI が親切で足した局所的な防御チェックが、今シーズンのテストを通したまま将来の変更余地を潰してしまう現象を設計段階から検知できること。
-->

> **ArchSig アドベントカレンダー 2026 — Day 5（実践ユースケース①：設計）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。今日から Day 11 までの 7 日間は **実践ユースケース編** です。昨日の Day 4 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![オンライン RPG の報酬ポスト設計を探索するエンジニアと ArchSig](../assets/archsig_advent_day05_cover.png)

「とりあえず AI に作らせてみて、動かなかったら直す」——AI 駆動開発ではついそう進めがちです。

でも、複数の業務ルールが絡み合う設計では、「一見いけそうなのに連立すると矛盾する企画案」や、「**今のテストは 100% 緑なのに、AI が親切で足した 1 行の防御チェックが来シーズンの変更余地を潰している**」といった罠が潜んでいます。単体テストは「この 1 ケースが落ちた」しか言えませんが、ArchSig はコードを 1 行も書く前に「どう調整しても絶対に解がないこと」や「将来の仕様変更に耐える余白」を計算で確かめられます。

> **開発ストーリー（Stage 1／ローンチ前・企画レビュー）**
> 今日から始まる **コア 4 日間（Day 5〜8）** では、オンライン RPG の **「報酬＆経済基盤（QuestVault）」** を題材に、ローンチ前の設計から Season 2 の大型アップデートまでを **ずっと同じ 1 枚の Law（設計ルール）** で貫きます。まずは全体マップの左端「**① 設計（Day 5）**」からスタートです。

![1枚の統一 Law で貫く開発サイクル（人とAI × ArchSig の2レーン分業）](../assets/archsig_advent_uc_cycle_ja.png)

---

## 1. 今回の題材：複数ルールが絡み合うオンライン RPG の報酬＆経済設計

オンライン RPG の報酬システムを想像してください。クエストの基本報酬に加えて、イベントボーナスが載り、そこから一定額がギルド還元枠（経済の回収・循環）へ回ります。

運営が守りたい経済ルールは、単一の足し算ではなく **複数の制約が同時に絡み合う連立構造** です。

1. **プレイヤー受取の収支整合（`payout_balance`）**: `基本報酬 + イベントボーナス - ギルド還元 == 1 日の配布上限（1,000 G）`
2. **シーズン経済循環枠（`economy_sink`）**: `イベントボーナス + ギルド還元 == シーズン循環枠（600 G）`
3. **将来のイベント拡張**: 来シーズンに「コラボブースト（`boost`）」を載せる企画が来ても、基本設計を壊さず追従できるようにしておきたい

これを AI エージェント（同梱 SKILL の `archsig-design-explore`）へ、普段の日本語で投げるだけです。数学の記号や DSL を人間が手書きする必要はありません。

> 「報酬＆経済基盤の設計案を比べたい。基本報酬・イベントボーナス・ギルド還元の収支が 1 日上限 1,000 G に一致し、ボーナス＋ギルド還元がシーズン循環枠 600 G に収まる条件で、将来のコラボブーストにも耐えられるか `archsig-design-explore` で確かめて」

エージェントが立ち上げる **スキーマ（Atom 定義: `*.atoms`）** と **統一 Law（`*.law`）** は、こんな形になります。

```text
// schemas/quest_vault.atoms（抜粋）
schema QuestVaultSchema version 1 {
  entity RewardEconomy "season reward and guild economy" {
    base_gold: Q "基本クエスト報酬";
    event_bonus: Q "イベントボーナス報酬";
    guild_tax: Q "ギルド還元枠";
    daily_cap: Q "1日の配布上限";
    season_budget: Q "イベント＋ギルド合計予算枠";
  }
}
```

```text
// laws/quest_vault.law（統一 Law の核）
law RewardRules using QuestVaultSchema {
  // 守りたい性質①: 基本報酬 + イベントボーナス - ギルド還元 == 1日上限
  invariant required payout_balance(p: RewardEconomy) {
    p.base_gold + p.event_bonus - p.guild_tax == p.daily_cap
  }

  // 守りたい性質②: イベントボーナス + ギルド還元 == シーズン循環枠
  invariant required economy_sink(p: RewardEconomy) {
    p.event_bonus + p.guild_tax == p.season_budget
  }

  // 将来来そうな要求: コラボブースト boost を引いてもボーナス基準枠が 400 を保つ
  invariant optional future_collab_boost(p: RewardEconomy, boost: Q) {
    p.event_bonus - boost == 400
  }

  // 調整してよい範囲: 上限と循環枠は固定し、3項目だけをコスト重み付きで調整
  change tune_economy(p: RewardEconomy, db: Q, de: Q, dg: Q) {
    fix p.daily_cap;
    fix p.season_budget;
    allow p.base_gold = p.base_gold + db cost 1;
    allow p.event_bonus = p.event_bonus + de cost 2;
    allow p.guild_tax = p.guild_tax + dg cost 3;
  }

  // 企画レビューで出た強気な要件: 基本700以上 かつ イベント500以上を同時要求
  change impossible_promo(p: RewardEconomy, db: Q, de: Q, dg: Q) {
    fix p.daily_cap;
    fix p.season_budget;
    allow p.base_gold = p.base_gold + db;
    allow p.event_bonus = p.event_bonus + de;
    allow p.guild_tax = p.guild_tax + dg;
    goal p.base_gold' >= 700;
    goal p.event_bonus' >= 500;
  }
}
```

ポイントは、**「守りたい性質（`invariant`）」と「触ってよい範囲（`change`）」を分けて書く** ことです。AI に「辻褄が合うように直して」と丸投げすると、上限 `daily_cap` や予算 `season_budget` ごと勝手に緩めてしまうことがありますが、`fix` で固定しておけば絶対に触らせません。

---

## 2. 計算①：手元の企画案が「どの制約にいくつ引っかかるか」を一括確認（`--why-not`）

設計レビューで「基本報酬 `700 G`、イベントボーナス `550 G`、ギルド還元 `150 G` でどう？」という案が出たとします。コードを書き始める前に、`archsig solve --why-not` で確かめます。

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --why-not p1.base_gold=700,p1.event_bonus=550,p1.guild_tax=150 -H
```

実際の出力は次の通りです。

```text
[REFUTED] solve (h_sol_7b12aa7fe028) — exit 1
Summary: `RewardRules.tune_economy` rejected assignment (p1.base_gold=700, p1.event_bonus=550, p1.guild_tax=150): 2 violated constraint(s)

Findings (2):
  1. [violation / blocking] invariant `RewardRules.payout_balance` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
  2. [violation / blocking] invariant `RewardRules.economy_sink` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

`--why-not` は最初の 1 件で止めずに **引っかかった制約をすべて列挙** します。`payout_balance`（`700 + 550 - 150 = 1100 != 1000`）だけでなく、`economy_sink`（`550 + 150 = 700 != 600`）も同時に破っていることが一発で返ります。

---

## 3. 計算②：「一見いけそうなのに絶対に成立しない企画」を実装前に見抜く（`--diagnose`）

設計レビューで本当に時間を奪われるのは、**個別の条件だけ見ると妥当そうなのに、連立すると絶対に解が存在しないケース** です。

たとえばオンライン RPG の企画会議で、経済プランナー（インフレ防止で日次上限 `1,000 G`・循環枠 `600 G` を死守）とイベント企画（目玉施策として基本 `700 G` 以上・イベントボーナス `500 G` 以上を死守）が綱引きになり、次のように降りてきたとします。

> 「上限 `1,000 G` と循環枠 `600 G` は守りつつ、**基本報酬は `700 G` 以上、イベントボーナスも `500 G` 以上** にして。あとはギルド還元でうまく調整してよ」

パッと見では「ギルド還元で調整すればいけそう」に思えます。しかし、2 本の等式を連立すると `base_gold = 1000 - event_bonus + guild_tax = 400 + 2 * guild_tax` となり、`event_bonus >= 500` から `guild_tax <= 100` が強制されるため、どんな配分にしても `base_gold` は最大 `600` しか出ません。

人間や LLM がこの状態に気づかず実装に入ると、「数値を少し変えては失敗する」試行錯誤を延々と繰り返します。ArchSig に `--diagnose` を渡すと、解が存在しないことの数学的な証明と **矛盾を引き起こしている最小のルール組（出力の `IIS`）** を返します。

```sh
archsig solve --change RewardRules.impossible_promo --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --diagnose -H
```

```text
[REFUTED] solve (h_sol_dce37f8fcb3d) — exit 1
Summary: RewardRules.impossible_promo: no rational halfspace solution exists (Farkas verified=true)

Findings (1):
  1. [obstruction / blocking] 有理半空間制約は矛盾しています
     （IIS: RewardRules.economy_sink_t0_0, RewardRules.payout_balance_t0_1, goal_0_t0_ineq_0, goal_1_t0_ineq_1）
     (farkas_halfspace_infeasible)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

矛盾の最小組（`IIS`）だけでなく、`Next Actions` に `ask_human: review_constraints_or_scope` が出るため、AI エージェントは無駄な試行錯誤を 1 手で切り上げて人間へ相談できます。実際のやり取りはこんな流れになります。

```text
👤 人間：「基本700以上・イベント500以上、上限1000・循環枠600で組めるか確かめて」
🤖 AI（archsig-design-explore）：Law を更新して `solve --diagnose` を実行
🛡️ ArchSig：`[REFUTED]` + `Next Actions: [ask_human: review_constraints_or_scope]`
🤖 AI：「連立すると基本報酬は最大 600 G で絶対に解がありません。循環枠を広げるか、基本・ボーナスの下限を見直しますか？」
```

人間が長い CLI フラグを暗記する必要はなく、ArchSig の `Next Actions` が AI の暴走や数値いじり無限ループを止める制御盤として働きます。

---

## 4. 計算③：設計候補を検算し、オフラインで根拠を残す（`solve` → `verify --on` → `explain`）

では、`--why-not` を外して、2 本の経済ルールを同時に満たす設計候補を計算します。

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[ESTABLISHED] solve (h_sol_268f83634795) — exit 0
Summary: RewardRules.tune_economy: exact Q affine solution(s) found

Candidates (8):
  #0: [repair] db=-2, de=-99, dg=-1 (cost=6)
     changes: p1.base_gold=698, p1.event_bonus=451, p1.guild_tax=149
  ...
  #3: [repair] db=0, de=-100, dg=0 (cost=6)
     changes: p1.base_gold=700, p1.event_bonus=450, p1.guild_tax=150
```

3 変数・2 本の等式には 1 次元の自由度があるため、複数の成立案が並びます。たとえば `#3` は `base_gold = 700` と `guild_tax = 150` を動かさず `event_bonus` だけを `450` にする案です。

出てきたハンドル（例：`h_sol_268f83634795`、実行ごとに変わるため手元の結果を使ってください）を使えば、コードを書き換える前に事前検算と証跡の照会まで完結します。

- **`archsig verify --on h_sol_268f83634795#3 --target RewardRules.payout_balance --target RewardRules.economy_sink -H`**: 仮想適用した状態が 2 本の不変条件をともに満たすか独立検算する。
- **`archsig explain h_sol_268f83634795 -H`**: 後からオフラインで「どの観測事実・どの計算バックエンド・どの検算を通ってこの設計案が出たか」をそのまま照会する。

「なぜこの数値・構造を選んだのか」が、議事録の記憶ではなく検算可能な証跡として残ります。

---

## 5. こんなこともできる：AI が親切で足した「防御チェック」で設計が硬直化するのを見抜く（`--future-req`）

ここからが ArchSig の計算核ならではの凄みです。

AI 駆動開発では、AI エージェントが「念のため安全側に倒しておきました」と、今シーズンの値に合わせた局所的な防御制約（たとえば `ai_defensive_tax_lock`: `p.guild_tax == 200`）を勝手に足すことがよくあります。

**今のシーズンだけ見れば、元の設計（`RewardRules`）も防御チェックを足した案（`RigidRewardRules`）も、全テスト 100% 緑で通ります。**

しかし来シーズン、「コラボイベントのブースト（`future_collab_boost`）」を載せる仕様変更が来たとき、どちらの設計が生き残るでしょうか？ コードを書く前に `--future-req` と `--compare-law` で比べます。

```sh
archsig solve --change RewardRules.tune_economy --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink \
  --future-req RewardRules.future_collab_boost --req-dir boost=1 \
  --compare-law RigidRewardRules -H
```

```text
[ESTABLISHED] solve (h_sol_bf59ab10ea29) — exit 0
Summary: RewardRules.tune_economy: first-order lift and smooth Fitting chart verified for future requirement `RewardRules.future_collab_boost`

Findings (1):
  1. [obstruction / warning] 理論比較 `RigidRewardRules` により 1 本の接方向が失われます (future_req_lost_tangent_directions)
     detail: lost_tangent_count=1, name=RigidRewardRules, new_tangent_dim=0, old_tangent_dim=1

Candidates (1):
  #0: [future_req_candidate] base (coker_dim=0, smooth=true, liftable=true, lost_dirs=1)
```

出力がはっきり差を突きつけました。

- **元の設計（`RewardRules`）**: `smooth=true, liftable=true` — 将来 `boost` が動いても、設計を壊さず滑らかに追従できる。
- **防御チェック追加案（`RigidRewardRules`）**: `new_tangent_dim=0` — 善意の防御チェック 1 本のせいで、将来の変更を受け止める自由度（出力では「接方向」と表示）が `1 → 0` に潰れて **変更の余地がなくなっている**。

テストがすべて通っていても、「次の仕様変更を受け止める余白が何次元残っているか」を設計段階で計算できるのが、ArchSig が単なるバリデータではない理由です。

---

## 6. この計算で保証されること・限界

実務で使ううえで、適用範囲も押さえておきます。

- **保証されること**: 記述した Law の上で、案の違反全列挙、矛盾の最小集合（IIS）、将来の微小な要求変化に対する追従可否と残存自由度を決定論的に計算し、検算可能な証跡（`evidence`）を残せます。
- **保証されないこと**: Law に書き忘れた企画意図や、実行時のレスポンス速度・DB 負荷などは対象外です。あくまで **「言語化して Law に置いた設計条件」** についての厳密な計算です。

---

## まとめと次回予告

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-design-explore`
- **AI への 1 文**: 「この設計案のルール同士に矛盾がないか、将来の仕様変更にも耐えられるか `archsig-design-explore` で確かめて」
- **最初に見る出力**: 解がないときの `IIS`（矛盾の最小組）と、`--future-req` の `lost_tangent_count`（失われる自由度）

今日は開発サイクルの **① 設計** として、コードを 1 行も書く前に 1 枚の統一 Law（`RewardRules`）を書き、ダメな案の違反列挙（`--why-not`）、不可能な企画要件の事前診断（`--diagnose`）、そして将来の変更耐性の比較（`--future-req`）を計算しました。

普通の設計書なら、実装が始まった瞬間に Wiki の隅で古びていきます。でも ArchSig の Law はここが出発点です。

明日の **Day 6「【UC② 実装・検証・修復】1 枚の Law で実装を観測し、違反を突き止めて直す」** では、AI エージェントがこの設計を複数ファイル（マスターデータ＋TypeScript ロジック）へ実装し、**今日書いたまったく同じ `RewardRules`** を使って、複数ファイルにまたがるバグの検出・LLM 読解の食い違い整理・最小変更修復までを一気に回します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
