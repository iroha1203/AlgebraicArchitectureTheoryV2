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
  2. 単体ではどちらも成立する並行 PR が、合流した瞬間にサービス横断の制約を破る衝突を「マージ前に」計算で止める手順（compose --merge）。
  3. 後半「こんなこともできる」：2 本ペアは全組 CI 緑なのに 3 本合流で初めて破綻する 3 者衝突と、初期値 0・トリガー未実装で全テストを素通りする分割 PR 潜伏配線を `--dual-probe` で PR #1 の時点で暴くキラーデモ。
-->

> **ArchSig アドベントカレンダー 2026 — Day 9（実践ユースケース⑤：チーム / 多言語）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。昨日までの Day 5〜8 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![多言語3チームの並行PRがバッグ容量で衝突する直前にシールドで止めるイメージ](../assets/archsig_advent_day09_cover.png)

AI エージェントを複数並べて開発すると、生産性は一気に上がります。その一方で、チーム開発で一番怖い事故も急増します。

**「PR #1 も PR #2 も単体テストは緑、Git のコンフリクトもゼロ。なのにマージした瞬間、システム全体の設計が壊れる」** という現象です。さらに厄介になると、「2 本ずつの結合テストは全部通るのに 3 本揃った瞬間だけ壊れる PR」や、「フィーチャーフラグ OFF で先行マージした PR に潜む未起動の配線」まで現れます。

しかも現実の現場では、サービスごとに Go・TypeScript・Rust と言語が分かれているため、特定言語の Linter や型チェッカではサービスをまたいだ衝突に気づけません。

> **開発ストーリー（Stage 5／ヒット後・多言語 3 チーム体制）**
> 昨日までのコア 4 日間（Day 5〜8）では、1 つの開発サイクルを統一 Law で貫く流れを見ました。今日からの **応用 3 日間（Day 9〜11）** では、その土台を **チーム並行開発・レガシーコード・並行処理** へ広げます。

---

## 1. 今回の現場：多言語 3 サービスのオンライン RPG 基盤

Day 5〜8 で扱ったオンライン RPG の規模が大きくなり、次の 3 サービス・複数チーム体制になったとします。

- **報酬サービス（Go）**: `services/reward/reward.go`（イベント報酬枠を管理）
- **インベントリサービス（TypeScript）**: `services/inventory/bag.ts`（バッグ総容量 `bag_cap = 1200` のうち、報酬枠 `reward_slot` とクラフト枠 `craft_slot` を配分）
- **経済バランスサービス（Rust）**: `services/economy/cap.rs`（1 日の上限管理）

ここで、2 つのチーム（または 2 体の AI エージェント）が同時に PR を出しました。

- **チーム A の PR（報酬チーム）**: イベントに合わせて、報酬枠を `500 → 700` へ引き上げたい（`GuildRules.pr_team_a`）。
- **チーム B の PR（クラフトチーム）**: 新クラフト機能に合わせて、クラフト枠を `500 → 600` へ引き上げたい（`GuildRules.pr_team_b`）。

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

次に、チーム A の PR とチーム B の PR をそれぞれ単体で `archsig solve` にかけ、共通予算 `bag_budget` を単独検算します。

- **チーム A 単独**: `700 + 500 = 1,200 <= 1,200` → **`[ESTABLISHED]`**
- **チーム B 単独**: `500 + 600 = 1,100 <= 1,200` → **`[ESTABLISHED]`**

しかも触るフィールドが別なので、Git ではすんなりマージできてしまいます。ここで、2 つの候補ハンドルを **`archsig compose --merge`** で合流させます。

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

ここで「GitHub Merge Queue で結合テストを回せばよいのでは？」と思うかもしれません。Merge Queue はマージ直前のキュー詰まりで初めて落ち、Go・TypeScript・Rust 全サービスを起動する重い E2E 環境が必要です。ArchSig は **PR 作成時点で環境起動ゼロ・数十ミリ秒** で衝突を止め、さらに次節のように結合テストの網すら抜ける事故まで捕捉できます。

```text
👤 人間：「イベント班（Go）とクラフト班（TS）の PR、定期メンテ前に同時マージして大丈夫？」
🤖 AI（archsig-observe）：両 PR のハンドルを `compose --merge` で合流判定
🛡️ ArchSig：`[REFUTED]`（`merged_invariant_violated`: `bag_budget` 超過）
🤖 AI：「単体では両方通りますが、同時マージでバッグ上限 1,200 を超えます。どちらかの枠を調整しますか？」
```

---

## 4. こんなこともできる：「2 本ずつは全部緑、3 本揃うと破綻」と「フラグ OFF 先行 PR の未起動配線」

ここまでは 2 本の PR の衝突でしたが、ArchSig の計算核はさらに厄介なマルチチーム事故も捕捉できます。

### ① 2 本ペアは全組 CI 緑なのに、3 本揃った瞬間だけ破綻する 3 者衝突（`compose --merge`）

Day 3 で触れた「どの 2 者間も問題ないのに 3 つ揃うと破綻する」現象（ペンローズの階段）の現場版です。ギルド取引ゲートウェイに対して 3 チームが独立に機能フラグを有効化する PR を出したとします（チーム A: クロスサーバー許可 `cross_server`、チーム B: 自動承認キャッシュ `auto_approve`、チーム C: セッション再利用 `session_reuse`）。セキュリティ規則として「3 つが同時に有効になるとアイテム増殖や不正取引が成立してしまう（`cross_server * auto_approve * session_reuse == 0 mod 2`）」があるとします。

実際に `archsig compose --merge` を実行すると、2 本ペア（`A+B`、`B+C`、`A+C`）はすべて `established` で通過します。ところが **3 本同時に合流させた瞬間だけ、`triple_lift` が破綻を止めます**。

```sh
# 2 本ペア（A + B）は通過
$ archsig compose --merge h_sol_cb5ade1815bd#0 h_sol_team_b#0 -H
[ESTABLISHED] compose (h_cmp_b17cc115465a) — exit 0
Summary: merged 2 PR handles on snapshot `v0` (2 updated slot(s); all invariants verified)

# 3 本同時（A + B + C）はマージ前に遮断
$ archsig compose --merge h_sol_cb5ade1815bd#0 h_sol_team_b#0 h_sol_team_c#0 -H
[REFUTED] compose (h_cmp_ce5ea890a27d) — exit 1
Summary: triple_lift merge across 3 PR handle(s): refuted
```

### ② フィーチャーフラグ OFF の先行 PR に潜む「未起動の配線」を PR #1 の時点で暴く（`--dual-probe`）

大型アップデートに向けて、フィーチャーフラグ OFF のまま小さな仕込み PR を先行マージする（トランクベース開発）のは現代の王道フローです。しかし PR #1 で、初期値 `0` の未使用レジスタを経由して公開残高へ繋がる 2 段シフト配線（`stage1 -> stage2 -> pub_gold`）が入り、起動トリガーは別 PR #2 で入る予定だったとします。

初期値が `0` でトリガーも無いため、**単体テストも、結合テストも、通常の全操作列検証（`verify --all-words`）も `established` で 100% 素通り** します。ところが **`--dual-probe`**（微小な変化を記号として流し込み、どこまで伝わるかを追う検査。出力では「双対数接プローブ」と表示）を付けた瞬間、次のようにフラグ ON 後に公開残高へ漏れる経路と正確なステップ数が暴かれます。

```sh
# 通常の --all-words は初期値 0 のため通過
$ archsig verify --snapshot v_pr1 --target PipeIntegrity.pub_gold_unchanged \
  --all-words --entity SleeperSchema.RewardPipe -H
[ESTABLISHED] verify (h_ver_0c7152709b87) — exit 0
Summary: safe scheme established on `SleeperSchema.RewardPipe` (stabilizing_word_length m0=2)

# --dual-probe を付けると、フラグ ON 後に公開残高へ漏れる経路をステップ数つきで捕捉
$ archsig verify --snapshot v_pr1 --target PipeIntegrity.pub_gold_unchanged \
  --all-words --dual-probe --entity SleeperSchema.RewardPipe -H
[REFUTED] verify (h_ver_13e1f1a0f3e5) — exit 1
Summary: safe scheme refuted on `SleeperSchema.RewardPipe` (shortest counterexample word found, m0=2)

Findings (3):
  1. [counterexample / blocking] 双対数接プローブ `pipe1__dual_stage1` で一次非減性／反例語 [tick -> tick] を検出
     at sleeper.go:1-2 [observed / static_analysis]
  2. [counterexample / blocking] 双対数接プローブ `pipe1__dual_stage2` で一次非減性／反例語 [tick] を検出
     at sleeper.go:1-2 [observed / static_analysis]
```

具体的な実行値としては `0` のままでも、「将来フラグを ON にして値が入ったら何手で公開残高へ漏れるか」を PR #1 の時点で捕捉できます。ここまでの判定の差を一覧にすると次の通りです。

| チェック対象 | 従来の単体／ペア CI | ArchSig の判定 |
| --- | :---: | :---: |
| 単体 PR（A / B / C それぞれ） | ✅ 通過 | ✅ 通過 |
| 2 本ペア合流（A+B / B+C / A+C） | ✅ 通過 | ✅ 通過 |
| **3 本同時合流（A+B+C）** | 見落としやすい | 🚨 **`triple_lift` でマージ前遮断** |
| **フラグ OFF 先行 PR の未起動配線** | ✅ 全テスト通過 | 🚨 **`--dual-probe` で PR #1 の時点で捕捉** |

このほか、チーム開発では **無停止の段階移行計画（`compose --migrate`）** も強力です。旧クライアントと新サーバーが混在するロールアウト途中（二重書きブリッジ期間）のどの瞬間もルールを破らないか、最小の一時ブリッジ数で移行順序を計算できます。さらに **公開 API の不足検出（`compose --visibility`）**、**サービス間 ID 統合の妥当性検査（`triage --aliases`）**、**粗い仕様と細かい実装の比較（`compose --compare-reading`）** も同じワークスペース上で回せます。

---

## 5. 適用範囲と限界

- **保証されること**: 複数のチーム・言語にまたがる観測モデルと変更候補を、共通の Law の上で決定論的に合流判定できます。
- **前提となること**: サービスをまたぐ共通の守りたい性質（`bag_budget`、`correspondence`、セキュリティ規則など）が Law として共有されている必要があります。また、ネットワーク遅延や分散トランザクションの競合といった実行時エラーは対象外です（並行状態の検証は Day 11 の TLA+ 連携で扱います）。

---

## まとめと次回予告

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-observe` ＋ `archsig-spec-check`
- **AI への 1 文**: 「複数サービスの観測を統合して、並行 PR 同士をマージしたときに衝突しないか `compose --merge` で確かめて」
- **最初に見る出力**: `merged_invariant_violated` / `triple_lift`、および先行 PR の `--dual-probe` 検出結果

今日は **複数チーム・多言語の並行開発** で起きる「単体では緑なのにマージすると壊れる」問題を、`compose --assemble` と `compose --merge` で合流前に止める手順と、さらに 3 者衝突やフラグ OFF 先行 PR の未起動配線を暴く応用まで確かめました。

さて、ここまでは「最初から Law があるプロジェクト」を前提にしてきました。では、**「仕様書がどこにもなく、5 年分のパッチが積み重なった数万行のレガシーコード」** を前にしたときはどうすればよいでしょうか？

明日の **Day 10「【UC⑥ レガシー適用】仕様書のないレガシーコードに挑む（アリアドネの幾何）」** では、コードを全部読まずに「次に読むべき最小の 1 箇所」を計算で割り出し、戦闘ログからブラックボックスの中身を復元するアプローチを紹介します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
