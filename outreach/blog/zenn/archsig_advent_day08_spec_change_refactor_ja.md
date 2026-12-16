---
title: "【UC④ 仕様変更・リファクタ】仕様変更とリファクタリング — 既存設計を維持できるか、設計からやり直すか"
emoji: "🔄"
type: "tech"
topics: ["archsig", "リファクタリング", "アーキテクチャ", "ai", "形式手法"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 8：UC④ 仕様変更・リファクタ）
- 想定読者: 仕様変更や内部データ構造のリファクタリングで「このまま直せるか、設計からやり直すべきか」の判断に悩むエンジニア・テックリード。Day 5〜7 を読んでいなくても単体で読める。
- 読後に届けたいもの:
  1. ソースコードを基準（SSOT）にしているため、コード変更後の行ズレ追従（lock --relocate）と影響ルール抽出（diff --impact）が安全に回る仕組み。
  2. 分岐①（既存設計を維持できる）：公開 API 境界を固定したまま内部構造を差し替えて安全か計算する手順（compose --internal-replace）。
  3. 分岐②（既存設計では詰む）：整数制約などの構造的な矛盾を実装前に見抜き（solve --diagnose）、Day 5 の設計フェーズへ戻る判断で開発サイクルが 1 周する全体像。
-->

> **ArchSig アドベントカレンダー 2026 — Day 8（実践ユースケース④：仕様変更・リファクタ）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。Day 5〜7 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![既存設計を維持する内部リファクタと、設計フェーズへ戻る分岐点のイメージ](../assets/archsig_advent_day08_cover.png)

ソフトウェア開発で一番判断が重い瞬間は、**大きな仕様変更やデータ構造リファクタリングが来たとき** です。

- 「今の設計のまま、内部の書き換えとテストだけで安全に片付くのか？」
- 「それとも、既存の設計ではどうやっても破綻するから、設計フェーズへ戻るべきなのか？」

この見極めを誤ると、実装の途中で行き詰まって丸ごと手戻りするか、あるいは公開 API の微妙な振る舞いを壊して本番事故を起こします。

![1枚の統一 Law で貫く開発サイクル（人とAI × ArchSig の2レーン分業）](../assets/archsig_advent_uc_cycle_ja.png)

**今日の現在地は右端の「④ 仕様変更・リファクタ（Day 8）」** です。Day 5〜7 で育ててきたオンライン RPG の報酬ポスト（QuestVault）に **シーズン 2 の大型アップデート** が来た場面で、**2 つの分岐（維持できる → テストへ ／ 維持できない → Day 5 の設計へ）** を ArchSig で判定します。

---

## 1. 準備：コードが変わってもモデルは腐らない（鮮度管理と影響抽出）

仕様変更の前に、まず実コードへコメントや小さな編集が入ったとします。従来の形式手法では「コードが 2 行ずれただけでモデルとの対応が壊れる」のが悩みでした。

ArchSig はソースコードを唯一の基準（SSOT）とし、`archsig.lock` で行範囲と抜粋ハッシュを管理します。同梱 SKILL の `archsig-diff-check` が行う流れはシンプルです。

1. `archsig status --freshness` で **「行位置だけずれた箇所（`line_shifted`）」** と **「中身が書き換わった箇所（`stale_content`）」** を区別して検出する。
2. 単なる行ズレなら `archsig lock --relocate` で安全に自動追従する（中身が変わった箇所は無断上書きせず安全停止し、確認後に `--rehash --anchor` で個別承認する）。
3. `archsig diff --impact --changed data/season1_rewards.json` で、今回の変更が影響する Law 宣言だけを抽出する。

実際に `src/reward_post.ts` の先頭へコメントを 2 行足して実行すると、次のように行ズレだけをきれいに追従してくれます。

```text
$ archsig status --freshness -H
[REFUTED] status — exit 1
Findings (2):
  1. [violation / blocking] anchor `src/reward_post.ts:4-7` shifted to 6-9 (line_shifted)

$ archsig lock --relocate -H
[ESTABLISHED] lock — exit 0
Summary: relocated 1 anchor(s), skipped 0
```

これで「全ルールを最初からやり直す」ことなく、影響する範囲だけに集中できます。

---

## 2. 分岐① 既存設計を維持できる：内部データ構造の安全な差し替え

シーズン 2 最初の依頼は **リファクタリング** です。

報酬ポストの内部保存形式を、旧来の「フラットな累計カウンタ（`legacy_counter`）」から「2 単位のバンドル保存（`bundle_slots`）」へ刷新します。ただし、**クライアントへ公開している API（`claimed_gold` と `remaining_quota`）から見える関係は 1 ミリも変えたくありません**。

旧構造と新構造のルールを並べ、公開境界（`expose client_api`）を固定します。

```text
// 旧構造（LegacyPostLayout）: 累計カウンタと残り枠の合計が常に 1000
law LegacyPostLayout using QuestVaultSchema {
  expose client_api(p: RewardPost) {
    reads p.claimed_gold, p.remaining_quota;
  }
  invariant required quota_conservation(p: RewardPost) {
    p.claimed_gold - p.legacy_counter == 0
    and p.legacy_counter + p.remaining_quota == 1000
  }
}

// 新構造（SlotPostLayoutValid）: 2 刻みのスロット数で表現しても総枠 1000 を保存
law SlotPostLayoutValid using QuestVaultSchema {
  expose client_api(p: RewardPost) { ... }
  invariant required quota_conservation(p: RewardPost) {
    p.claimed_gold - 2 * p.bundle_slots == 0
    and 2 * p.bundle_slots + p.remaining_quota == 1000
  }
}
```

ここで `archsig compose --internal-replace` を実行します。まず、うっかり総枠の換算を `1200` と間違えた新構造（`SlotPostLayoutBroken`）で試すと、すぐ弾かれます。

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutBroken \
  --snapshot v_design -H
```

```text
[REFUTED] compose (h_cmp_acf9c4890be8) — exit 1
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutBroken`: refuted
```

次に、総枠 `1000` を正しく保つ `SlotPostLayoutValid` で実行します。

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutValid \
  --snapshot v_design -H
```

```text
[ESTABLISHED] compose (h_cmp_20d5915609e1) — exit 0
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyPostLayout` and `SlotPostLayoutValid`
```

公開 API から見える関係が一致すると判定されました。さらに、**`archsig verify --closed-scope`** を使えば「公開 API を一切いじらず、局所変更の範囲だけで今後の違反も直せるか」まで事前に確認できます。これで **「既存設計を維持したまま、内部書き換えと Day 7 のテストフェーズへ進んでよい」**（全体図の緑の戻り矢印）と胸を張って判断できます。

---

## 3. 分岐② 既存設計では維持できない：整数制約の詰まりで設計へ戻る

続いて 2 つ目の依頼は **新しい仕様変更** です。

企画から「シーズン 2 では 2 人パーティで報酬プール `101 G` を **1 ゴールド単位の整数（`Z`）で厳密に均等割り** したい（端数切り捨てや 0.5 ゴールドは禁止）」という新 Law（`2 * s.share == 101`）が追加されました。

一見すると小さな数値変更に見えますが、`archsig solve --diagnose --rational-relax` を走らせるとどうなるでしょうか。

```sh
archsig solve --change PartySplitRules.adjust_share \
  --target PartySplitRules.odd_even_split \
  --snapshot v_design --diagnose --rational-relax -H
```

```text
[REFUTED] solve (h_sol_f71151147c4c) — exit 1
Summary: PartySplitRules.adjust_share: no integer repair exists under Z SNF exact arithmetic

Findings (3):
  1. [realization / info] 有理緩和参考解（Z 判定とは厳密分離）: ds=1/2 (rational_relaxation_comparison)
  3. [obstruction / blocking] 有理可解・整数不可解障害
     （mod 2^2 = 4 で局所非可解、SNF合意=true） (integer_prime_power_unsolvable)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

ArchSig は「元の取り分 `50 G` に `ds = 1/2` を足せば `50.5 G` ずつに分けられる」という参考情報と、**「しかし整数（`Z`）の厳密判定では `mod 2^2 = 4` で構造的に絶対に解が存在しない」** という判定を厳密に分離して返します。

コードを書いてから悩む必要はありません。ここで **「既存設計では維持できない → Day 5 の設計フェーズへ戻り、総枠を偶数にするか端数配分ルールを設計し直す」**（全体図のオレンジの戻り矢印）と即決できます。

---

## 4. コア 4 日間のまとめと、明日からの応用 3 日間

これで、**「1 枚の統一 Law で貫く開発サイクル」** が 1 周しました。

- **Day 5（設計）**: コードを書く前に Law を書き、設計案の探索と将来の変更耐性を比べる。
- **Day 6（実装・検証・修復）**: 同じ Law で実装の違反と読解の食い違いを突き止め、最小変更で直す。
- **Day 7（テスト設計・最適化）**: 同じ Law の上で、バグを見逃さずにテストを束ねる入力を設計する。
- **Day 8（仕様変更・リファクタ）**: 同じ Law を軸に、「内部差し替えで済むか／設計へ戻るか」を計算で分岐する。

明日からの **応用 3 日間（Day 9〜11）** では、この開発サイクルをさらに過酷な現場へ広げます。

まずは明日の **Day 9「【UC⑤ チーム / 多言語】『単体では通るのにマージすると壊れる』を防ぐ」**。Go・TypeScript・Rust の 3 チームが並行して PR を出す現場で、単体では両方緑の PR 同士がマージした瞬間に破綻する事故を、合流前に計算で止めます。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
