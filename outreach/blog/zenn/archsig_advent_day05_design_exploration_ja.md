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
  2. コードを 1 行も書く前に、「なぜこの設計案は詰むのか（--why-not）」「どんな設計なら成立するか（solve）」「将来の仕様変更に耐えるのはどちらか（--future-req）」を計算で確かめる手順。
  3. AI エージェント（同梱 SKILL）と ArchSig の 2 レーン分業で、設計の手戻りを減らす感覚。
-->

> **ArchSig アドベントカレンダー 2026 — Day 5（実践ユースケース①：設計）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。今日から Day 11 までの 7 日間は **実践ユースケース編** です。昨日の Day 4 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![オンライン RPG の報酬ポスト設計を探索するエンジニアと ArchSig](../assets/archsig_advent_day05_cover.png)

「とりあえず AI に作らせてみて、動かなかったら直す」——AI 駆動開発ではついそう進めがちです。

でも、設計の段階でルール同士が矛盾していたり、次のイベント追加で詰む構造だったりすると、実装したあとでテストもコードも丸ごと書き直す羽目になります。

今日から始まる **コア 4 日間（Day 5〜8）** では、オンライン RPG の **「報酬ポスト＆一括受領システム（QuestVault）」** を題材に、**設計・実装・テスト・仕様変更のすべてを、ずっと同じ 1 枚の Law（設計ルール）で貫く** 開発サイクルを 1 周体験します。

まずは全体マップで、今日の現在地を確認しましょう。

![1枚の統一 Law で貫く開発サイクル（人とAI × ArchSig の2レーン分業）](../assets/archsig_advent_uc_cycle_ja.png)

**今日の現在地は左端の「① 設計（Day 5）」** です。

---

## 1. 今回の題材：オンライン RPG の「報酬ポスト」で起きがちな事故

オンライン RPG の「報酬ポスト」を想像してください。クエストをクリアするとゴールドがポストに届き、「まとめて受け取る」ボタンで一括受領できます。

この手のシステムで運営が一番恐れるのは、**「無限ゴールド増殖バグ」** と **「1 日の配布上限オーバーによるゲーム経済の崩壊」** です。企画から降りてきた守りたい条件はシンプルに次の 2 つです。

1. **基本報酬とイベントボーナスの合計は、1 日の上限（1,000 G）にぴったり収める**
2. **将来「イベントブースト（追加報酬）」を載せるキャンペーンが来ても、基本設計を壊さず対応できるようにしておきたい**

これを AI エージェント（同梱 SKILL の `archsig-design-explore`）へ、次のように普通の日本語で投げるだけです。数学の記号や DSL を人間が手書きする必要はありません。

> 「報酬ポストの設計案を比べたい。基本報酬とボーナスの合計は 1 日上限 1,000 G に固定。将来イベントブーストが来たときにも耐えられるか、`archsig-design-explore` で確かめて」

エージェントが立ち上げる最小の **スキーマ（Atom 定義: `*.atoms`）** と **設計ルール（Law: `*.law`）** は、こんな形になります。

```text
// schemas/quest_vault.atoms（今回使う項目だけ抜粋）
schema QuestVaultSchema version 1 {
  entity RewardPost "daily quest reward post" {
    base_gold: Q "基本クエスト報酬";
    bonus_gold: Q "イベントボーナス報酬";
    cap_gold: Q "1 日の報酬上限";
  }
}
```

```text
// laws/quest_vault.law（統一 Law の核）
law RewardRules using QuestVaultSchema {
  // 守りたい性質: 基本報酬 + ボーナス == 上限
  invariant required within_cap(p: RewardPost) {
    p.base_gold + p.bonus_gold == p.cap_gold
  }

  // 将来来そうな要求: イベントブースト boost を引いても基本枠が 600 に収まること
  invariant optional future_event_boost(p: RewardPost, boost: Q) {
    p.base_gold - boost == 600
  }

  // 調整してよい範囲: 上限は固定し、基本報酬(コスト1)とボーナス(コスト3)を変えてよい
  change tune_reward(p: RewardPost, db: Q, dn: Q) {
    fix p.cap_gold;
    allow p.base_gold = p.base_gold + db cost 1;
    allow p.bonus_gold = p.bonus_gold + dn cost 3;
  }

  change impossible_cut(p: RewardPost, db: Q) {
    fix p.cap_gold;
    fix p.bonus_gold;
    allow p.base_gold = p.base_gold + db;
    goal p.base_gold' <= 0;
  }
}

// 設計比較用の代替案
law AltRewardRules using QuestVaultSchema {
  invariant required within_cap(p: RewardPost) {
    p.base_gold + p.bonus_gold == p.cap_gold and p.base_gold == 700
  }
}
```

ポイントは、**「守りたい性質（`invariant`）」と「触ってよい範囲（`change`）」を分けて書く** ことです。AI に「いい感じに直して」と丸投げすると、上限 `cap_gold` ごと勝手に緩めて辻褄を合わせてしまうことがありますが、`fix p.cap_gold;` と書いておけば絶対に触らせません。

---

## 2. 計算①：手元の設計案が「なぜダメか」を一発で聞く（`--why-not`）

設計レビューで「基本報酬 600 G・イベントボーナス 500 G・上限 1,000 G でどう？」という案が出たとします。仮のマスターデータ案（`data/season1_rewards.json`）をスナップショット `v_design` に置き、コードを書き始める前に `archsig solve --why-not` で確かめます。

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap \
  --why-not p1.base_gold=600,p1.bonus_gold=500 -H
```

実際の出力は次の通りです。

```text
[REFUTED] solve (h_sol_6057bd83fff1) — exit 1
Summary: `RewardRules.tune_reward` rejected assignment (p1.base_gold=600, p1.bonus_gold=500): 1 violated constraint(s)

Findings (1):
  1. [violation / blocking] invariant `RewardRules.within_cap` violated at p=@v_design/p1 (why_not_invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

ルールが増えた設計でも、`--why-not` は途中で止めずに **引っかかった制約をすべて列挙** します。「なんとなくダメそう」ではなく、どの Law にぶつかったかが即座に返ります。

---

## 3. 計算②：そもそも「直せない設計」を見抜く（`--diagnose`）

さらに厄介なのは、「上限もボーナスも固定したまま、基本報酬を 0 以下にしたい」のように、**条件同士が矛盾していて絶対に解が存在しないケース** です。

人間や LLM がこの状態にはまると、「パラメータを少し変えては失敗する」試行錯誤を延々と繰り返します。ArchSig に `--diagnose` を渡すと、解が存在しないことと **矛盾を引き起こしている最小のルール組** を返します。

```sh
archsig solve --change RewardRules.impossible_cut --snapshot v_design \
  --target RewardRules.within_cap --diagnose -H
```

```text
[REFUTED] solve (h_sol_482fc8182b93) — exit 1
Summary: RewardRules.impossible_cut: no rational halfspace solution exists (Farkas verified=true)

Findings (1):
  1. [obstruction / blocking] 有理半空間制約は矛盾しています
     （IIS: RewardRules.within_cap_t0_0, goal_0_t0_ineq_0） (farkas_halfspace_infeasible)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

ここで嬉しいのは、矛盾の最小集合（`IIS`）だけでなく `Next Actions` まで返ってくることです。AI エージェントはこの出力を見て、「今の調整範囲では解けない。変更範囲を広げるか、ルールを見直すか人間に相談しよう」と自動でエスカレーションできます。

---

## 4. 計算③：将来のイベント追加に耐えられる設計を比べる（`--future-req`）

ここからが ArchSig ならではの設計探索です。

今、2 つの設計案で迷っているとします。

- **現行案（`RewardRules`）**: `base_gold + bonus_gold == cap_gold` を守りつつ、`base_gold` と `bonus_gold` の配分に自由度を残す。
- **代替案（`AltRewardRules`）**: 仕様をシンプルにするため、`base_gold == 700` と固定値にしてしまう。

今のシーズンだけ見れば、どちらも要件を満たします。しかし将来「イベントブースト（`future_event_boost`）」が追加されたとき、どちらの設計なら壊れずに追従できるでしょうか？

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap \
  --future-req RewardRules.future_event_boost --req-dir boost=1 \
  --compare-law AltRewardRules -H
```

```text
[ESTABLISHED] solve (h_sol_68804ce98ab8) — exit 0
Summary: RewardRules.tune_reward: first-order lift and smooth Fitting chart verified for future requirement `RewardRules.future_event_boost`

Findings (1):
  1. [obstruction / warning] 理論比較 `AltRewardRules` により 1 本の接方向が失われます (future_req_lost_tangent_directions)
     detail: lost_tangent_count=1, name=AltRewardRules, new_tangent_dim=0, old_tangent_dim=1

Candidates (1):
  #0: [future_req_candidate] base (coker_dim=0, smooth=true, liftable=true, lost_dirs=1)
```

出力がはっきり差を教えてくれました。

- **現行案（`RewardRules`）**: `smooth=true, liftable=true` — 将来 `boost` が動いても、設計を壊さず滑らかに追従できる。
- **代替案（`AltRewardRules`）**: `new_tangent_dim=0` — `base_gold == 700` と固定してしまったせいで、将来の変更を受け止める自由度（接方向）が 1 本失われて 0 になる。

（Day 3 の数学編で見た「微小な変更への追従」が、ここでは **「次の仕様変更を受け止められる余白が何本残っているか」** として現れています。）

---

## 5. こんなこともできる：設計候補を「ハンドル」で事前検算＆オフライン説明

今度は `--why-not` を外して、上限を守れる配分を探します。

```sh
archsig solve --change RewardRules.tune_reward --snapshot v_design \
  --target RewardRules.within_cap -H
```

この例では `solve` のハンドルが `h_sol_c29bf6f2ff9d`、最初の候補が `#0` です。手元で試すときは、実行結果に表示されたハンドルを使ってください。

- **`archsig verify --on h_sol_c29bf6f2ff9d#0 --target RewardRules.within_cap -H`**: コードを書き換える前に、その候補を適用した仮想状態が合計と上限の一致を保つか事前検算する。
- **`archsig explain h_sol_c29bf6f2ff9d -H`**: 後からオフラインで「どの観測事実・どの計算バックエンド・どの検算を通ってこの設計案が出たか」をそのまま照会する。

```text
[ESTABLISHED] explain (h_sol_c29bf6f2ff9d) — exit 0
Summary: explained `h_sol_c29bf6f2ff9d` (solve, verdict=established, ir_sync=matched, verified=true)

1. Observed Facts & Sources (count=3/3, missing=0, scope=dependency_scoped, ir_sync=matched):
   - @v_design/p1.base_gold = 600 [observed / static_analysis] at data/season1_rewards.json:2-5
   - @v_design/p1.bonus_gold = 500 [observed / static_analysis] at data/season1_rewards.json:2-5
   - @v_design/p1.cap_gold = 1000 [observed / static_analysis] at data/season1_rewards.json:2-5
2. Applicability Checks (satisfied=true):
   - [PASS] algebraic_solve_reeval: verified 8 candidate(s)
3. Backends & Evidence Summary:
   - backend `shigure_solve`, `preservation` / certificate `affine_q`
```

「なぜこの設計を選んだのか」が、議事録の記憶ではなく検算可能な証跡として手元に残ります。

---

## 6. この計算で保証されること・限界

実務で使ううえで、適用範囲もはっきり押さえておきます。

- **保証されること**: 記述した Law（数式・制約モデル）の上で、案の矛盾・最小の矛盾ルール組・将来の小さな要求変化に対する追従可否を決定論的に計算し、検算可能な証拠（`evidence`）を残せます。
- **保証されないこと**: Law に書き忘れた企画意図や、実行時のレスポンス速度・DB 負荷などは対象外です。あくまで **「言語化して Law に置いた設計条件」** についての厳密な計算です。

---

## まとめと次回予告

今日は開発サイクルの **① 設計** として、コードを 1 行も書く前に 1 枚の統一 Law（`RewardRules`）を書き、ダメな案の理由（`--why-not`）、不可能な条件の診断（`--diagnose`）、将来の変更耐性の比較（`--future-req`）を計算しました。

普通の設計書なら、実装が始まった瞬間に Wiki の隅で古びていきます。でも ArchSig の Law はここが出発点です。

明日の **Day 6「【UC② 実装・検証・修復】1 枚の Law で実装を観測し、違反を突き止めて直す」** では、AI エージェントがこの設計を実装し、**今日書いたまったく同じ `RewardRules`** を使ってバグの検出・読解の食い違い整理・最小変更での修復までを一気に回します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
