---
title: "【UC⑤ チーム / 多言語】「単体では通るのにマージすると壊れる」を防ぐ"
emoji: "🧩"
type: "tech"
topics: ["archsig", "マイクロサービス", "アーキテクチャ", "ai", "チーム開発"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 9：UC⑤ チーム / 多言語）
- 想定読者: 複数チームや複数 AI エージェントで並行 PR を回している開発者、多言語マイクロサービスのアーキテクト。Day 5〜8 を読んでいなくても単体で読める。
- 読後に届けたいもの:
  1. 言語の異なる複数サービス（Go / TypeScript / Rust）の観測データを、同じスキーマと Law の上で統合検証する方法（compose --assemble）。
  2. 単体ではどちらも成立する 2 本の並行 PR が、合流した瞬間に全体の容量・予算ルールを破る衝突を「マージ前に」計算で止める手順（compose --merge）。
  3. サービス間の ID 統合の安全性（triage --aliases）や段階移行（compose --migrate）へ広がるチーム開発での使いどころ。
-->

> **ArchSig アドベントカレンダー 2026 — Day 9（実践ユースケース⑤：チーム / 多言語）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。昨日までの Day 5〜8 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![多言語3チームの並行PRがバッグ容量で衝突する直前にシールドで止めるイメージ](../assets/archsig_advent_day09_cover.png)

AI エージェントを複数並べて開発すると、生産性は一気に上がります。その一方で、チーム開発で一番怖い事故も急増します。

**「PR #1 も PR #2 も単体テストは緑、Git のコンフリクトもゼロ。なのにマージした瞬間、システム全体の設計が壊れる」** という現象です。

しかも現実の現場では、サービスごとに Go・TypeScript・Rust と言語が分かれているため、特定言語の Linter や型チェッカではサービスをまたいだ衝突に気づけません。

昨日までのコア 4 日間（Day 5〜8）では、1 つの開発サイクルを統一 Law で貫く流れを見ました。今日からの **応用 3 日間（Day 9〜11）** では、その土台を **チーム並行開発・レガシーコード・並行処理** へ広げます。

---

## 1. 今回の現場：多言語 3 サービスのオンライン RPG 基盤

Day 5〜8 で扱ったオンライン RPG の規模が大きくなり、次の 3 サービス・複数チーム体制になったとします。

- **報酬サービス（Go）**: `services/reward/reward.go`（イベント報酬枠を管理）
- **インベントリサービス（TypeScript）**: `services/inventory/bag.ts`（バッグ総容量 `bag_cap = 1200` のうち、報酬枠 `reward_slot` とクラフト枠 `craft_slot` を配分）
- **経済バランスサービス（Rust）**: `services/economy/cap.rs`（1 日の上限管理）

ここで、2 つのチーム（または 2 体の AI エージェント）が同時に PR を出しました。

- **チーム A の PR**: イベントに合わせて、報酬枠を `500 → 700` へ引き上げたい（`GuildRules.pr_team_a`）。
- **チーム B の PR**: 新クラフト機能に合わせて、クラフト枠を `500 → 600` へ引き上げたい（`GuildRules.pr_team_b`）。

しかし、システム全体には **「報酬枠 + クラフト枠 <= バッグ総容量（1,200）」** という共通の Law（`GuildRules.bag_budget`）があります。

```text
// laws/guild.law（要点抜粋）
law GuildRules using GuildSchema {
  invariant optional reward_target(i: InventorySvc) { i.reward_slot == 700 }
  invariant optional craft_target(i: InventorySvc)  { i.craft_slot == 600 }
  invariant required bag_budget(i: InventorySvc)    { i.reward_slot + i.craft_slot <= i.bag_cap }

  // Go の報酬サービスと TypeScript のインベントリを対応づける
  correspondence reward_to_bag(r: RewardSvc -> i: InventorySvc) {
    map r.player_id -> i.owner_id;
    map r.reward_gold -> i.reward_slot;
  }

  change pr_team_a(i: InventorySvc, dr: Q) { fix i.bag_cap; allow i.reward_slot = i.reward_slot + dr; }
  change pr_team_b(i: InventorySvc, dc: Q) { fix i.bag_cap; allow i.craft_slot = i.craft_slot + dc; }
}
```

常に守るのは `required` の `bag_budget` です。各チームが今回達成したい目標は `optional` にして、それぞれの `solve` で `--target` に指定します。

ArchSig は言語固有のパーサを持たないため、Go・TypeScript・Rust のどれであっても、同じスキーマと Law へ記録して横断計算できます。

---

## 2. 計算①：チーム別の観測モデルを 1 つに統合する（`compose --assemble`）

まずは、報酬チーム（Go）が作ったスナップショット `v_go` と、インベントリチーム（TypeScript）が作ったスナップショット `v_ts` を、対応関係 `reward_to_bag` で 1 つの全体モデルへ統合します。

```sh
archsig compose --assemble \
  --correspondence GuildRules.reward_to_bag \
  --snapshots v_go,v_ts --join r1.player_id==i1.owner_id -H
```

各チームが自分の担当サービスだけを独立に観測しても、`compose --assemble` がプレイヤー ID の対応を繋いで全体のルール適合性を検査します。

---

## 3. 計算②：単体では通る 2 本の PR を「マージ前に」合流判定する（`compose --merge`）

ここからが本番です。まず、チーム A の PR とチーム B の PR をそれぞれ単体で `archsig solve` にかけます。

**チーム A の PR（単体）**:

```sh
archsig solve --change GuildRules.pr_team_a \
  --target GuildRules.reward_target --snapshot v_ts -H
```

```text
[ESTABLISHED] solve (h_sol_7dc4ec2e63ba) — exit 0
Candidates (1):
  #0: [repair] dr=200 (cost=1)
     changes: i1.reward_slot=700
```

**チーム B の PR（単体）**:

```sh
archsig solve --change GuildRules.pr_team_b \
  --target GuildRules.craft_target --snapshot v_ts -H
```

```text
[ESTABLISHED] solve (h_sol_bfe9ae12f08e) — exit 0
Candidates (1):
  #0: [repair] dc=100 (cost=1)
     changes: i1.craft_slot=600
```

ここで `solve` が確認したのは、それぞれのチームの目標です。各候補を単独で適用したとき、共通の予算も守れているか検算しましょう。以下のハンドルは、手元の `solve` が返したものに読み替えてください。

```sh
archsig verify --on h_sol_7dc4ec2e63ba#0 --target GuildRules.bag_budget -H
archsig verify --on h_sol_bfe9ae12f08e#0 --target GuildRules.bag_budget -H
```

A 単独なら `700 + 500 = 1,200`、B 単独なら `500 + 600 = 1,100`。どちらも上限以内で **`[ESTABLISHED]`** です。しかも触るフィールドが別なので、Git ではすんなりマージできそうです。

ここで、2 つの候補ハンドルを **`archsig compose --merge`** で合流させます。

```sh
archsig compose --merge h_sol_7dc4ec2e63ba#0 h_sol_bfe9ae12f08e#0 -H
```

```text
[REFUTED] compose (h_cmp_6bac6365c161) — exit 1
Summary: GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1

Findings (1):
  1. [obstruction / blocking] GuildRules.bag_budget: invariant `GuildRules.bag_budget` violated at i=@v_ts/i1 (merged_invariant_violated)
```

**マージボタンを押す前に、`merged_invariant_violated` で確実に止まりました。**

チーム A は `reward_slot = 700`、チーム B は `craft_slot = 600` にしたため、合流した瞬間に `700 + 600 = 1,300 > 1,200` となり、全体予算 `bag_budget` が破綻することを見抜いたのです。

---

## 4. こんなこともできる：チーム開発で効く 4 つの応用

大規模なサービス横断開発では、`compose --merge` とあわせて次の 4 つも強力な武器になります。

- **公開 API の不足を見つける（`archsig compose --visibility`）**: 「チーム間で共有している公開 API だけでは衝突を見落とす（偽一致が起きる）」場合、最小限どの 1 項目を追加公開すれば安全に判定できるかを計算します。
- **別名・ID 統合の妥当性チェック（`archsig triage --aliases`）**: 「報酬サービスの `player_id` と外部連携サービスの `account_id` を同一 ID として統合してよいか？」を、公開 API の振る舞いや前提条件の食い違いから判定します。
- **無停止の段階移行計画（`archsig compose --migrate`）**: 旧仕様から新仕様へ一気に切り替えられないとき、「1 ステップあたりの変更幅」を守りながら安全に移行できる手順が存在するかを計算します。
- **粗い仕様と細かい実装のズレ検査（`archsig compose --compare-reading`）**: 企画書の粗いモデルと実装の細かいモデルの間で、条件分岐のすり抜けが起きないかを比較します。

---

## 5. 適用範囲と限界

- **保証されること**: 複数のチーム・言語にまたがる観測モデルと変更候補を、共通の Law の上で決定論的に合流判定できます。
- **前提となること**: サービスをまたぐ共通の守りたい性質（ここでは `bag_budget` や `correspondence`）が Law として共有されている必要があります。また、ネットワーク遅延や分散トランザクションの競合といった実行時エラーは対象外です（並行状態の検証は Day 11 の TLA+ 連携で扱います）。

---

## まとめと次回予告

今日は **複数チーム・多言語の並行開発** で起きる「単体では緑なのにマージすると壊れる」問題を、`compose --assemble` と `compose --merge` で合流前に止める手順を確かめました。

さて、ここまでは「最初から Law があるプロジェクト」を前提にしてきました。では、**「仕様書がどこにもなく、5 年前のコードだけが鎮座しているレガシーシステム」** を前にしたときはどうすればよいでしょうか？

明日の **Day 10「【UC⑥ レガシー適用】仕様書のないレガシーコードに挑む（アリアドネの幾何）」** では、コードを全部読まずに「次に読むべき最小の 1 箇所」を計算で割り出し、戦闘ログからブラックボックスの中身を復元するアプローチを紹介します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
