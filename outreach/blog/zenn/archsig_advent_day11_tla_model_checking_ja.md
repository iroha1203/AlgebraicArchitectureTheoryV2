---
title: "【UC⑦ 並行処理・状態遷移】TLA+ を手書きしないモデル検査"
emoji: "🔁"
type: "tech"
topics: ["archsig", "tla", "形式手法", "並行処理", "アーキテクチャ"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 11：UC⑦ 並行処理・状態遷移）
- 想定読者: 並行アクセスや状態遷移のバグ（レースコンディション・二重付与・デッドロック）を潰したいエンジニア、TLA+ に興味はあるが手書き・二重管理が重いと感じている開発者。
- 読後に届けたいもの:
  1. ArchSig の計算核で扱える範囲と、TLA+（TLC）へ委ねる境界をツール自身が自動検知する仕組み（verify --all-words）。
  2. 普段使っている統一 Law とソースコード（SSOT）から、.tla / .cfg / 対応表を自動導出し（tla export）、二重管理ゼロでモデル検査を回せる体験。
  3. TLC の反例トレースや有限境界内での通過結果を、元の ArchMap へ原始値として還流し（tla ingest）、有限検査（bounded=true）と無条件の全称証明を混同しない規律。
-->

> **ArchSig アドベントカレンダー 2026 — Day 11（実践ユースケース⑦：並行処理・状態遷移）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。実践ユースケース編の最終回です。昨日までの記事を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![スマホとPCの2端末から報酬を二重に受け取るバグをTLA+で捉えるイメージ](../assets/archsig_advent_day11_cover.png)

Day 2（思想編）で、こんなお話をしました。

> 「TLA+ は並行処理やデッドロックの網羅探索で圧倒的に強力。ただ、独立した `.tla` ファイルを手書きしてコードと二重管理するのが重すぎた。ソースコードを SSOT にする ArchSig なら、必要なときだけ `.tla` を自動生成して結果だけを還流できる」

今日はその予告を回収する回です。**TLA+ を 1 行も手書きせず**、オンライン RPG の報酬ポストで起きる **「受け取ったはずの報酬がもう一度もらえるバグ」** をモデル検査で仕留めます。

---

## 1. 今回の現場：「まとめて受け取る」を 2 回押すと？

Day 5〜7 で扱った報酬ポストの受領処理を思い出してください。スマホで受け取った直後に PC でもボタンを押したら、ゴールドがまた増えました。実はこのバグ、同じ端末で順に 2 回押しても再現します。

```ts
// src/concurrent_claim.ts
export function claimReward(claimedGold: number, amount: number, open: boolean): number {
  if (!open || amount < 1) return claimedGold;
  // 加算してもポストが開いたままなので、次の受領も通ってしまう
  return claimedGold + amount;
}
```

今回は 1 回の受領を 1 つの操作として、所持金が **上限 10 を超える手順** を探します。端末ごとの処理の割り込みは扱いません。初期状態は `gold = 6`、`post_open = true` です。

```text
law ConcurrencyRules using VaultConcSchema {
  invariant required no_gold_duplication(w: Wallet) {
    w.gold <= 10
  }

  operation claim(w: Wallet, amount: Z) when w.post_open and amount >= 1 {
    w.gold' = w.gold + amount;
  }
}
```

注目したいのは `when w.post_open and amount >= 1` の部分です。数値の大小比較（`amount >= 1`）を含む条件付きの状態遷移になっています。

---

## 2. ステップ①：「ここは TLA+ の出番」を ArchSig 自身が検知する

まずは普段通り、`archsig verify --all-words` で「`claim` 操作を何度繰り返しても `no_gold_duplication` が壊れないか」を聞いてみます。

```sh
archsig verify --snapshot v0 \
  --target ConcurrencyRules.no_gold_duplication \
  --all-words --entity VaultConcSchema.Wallet -H
```

```text
[UNDETERMINED] verify (h_ver_aae21c06442e) — exit 2
Summary: guarded operation(s) [ConcurrencyRules.claim] depend on unbounded numeric/non-finite state in guard or branch; uniform word-length bound does not exist (Prop 24.7)

Findings (1):
  1. [undetermined_reason / blocking] guarded operation(s) [ConcurrencyRules.claim] depend on unbounded numeric/non-finite state ... (guarded_operation_requires_model_check)
     at src/concurrent_claim.ts:1-5 [observed / static_analysis]

Next Actions (1):
  - [run_tla] archsig tla export --snapshot v0 --law-module ConcurrencyRules --out .archsig/tla/run1 --create-parents
    guarded operation requires TLA+ bounded model checking
```

ここが ArchSig の誠実な設計です。同じ `when` ガードでも、`Bool` や有限の列挙型だけなら外部ツール不要で純 Rust エンジンが直接判定します。一方、**数値比較ガード（`amount >= 1`）** が入った瞬間だけ、SHIGURE エンジンは「一様な有限手数チェックでは言い切れない」と自分で判断し、誤魔化さずに **`[UNDETERMINED]`（`guarded_operation_requires_model_check`）** と **`archsig tla export` のコマンド案内** を返します。

---

## 3. ステップ②：統一 Law から TLA+ 仕様を自動生成する（`tla export`）

案内された通り、状態の範囲（`gold=0..12`, `claim.amount=1..4`）だけを指定して `archsig tla export` を叩きます。

```sh
archsig tla export --law-module ConcurrencyRules --snapshot v0 \
  --bound gold=0..12 --param claim.amount=1..4 --out tla_out --overwrite -H
```

```text
[ESTABLISHED] tla export (h_tla_22518e660f49) — exit 0
Summary: exported TLA+ module `ConcurrencyRules_v0` (2 variables, 1 actions, 1 invariants, finite_model_bounded)
```

これだけで、`tla_out/` の中に `.tla`・`.cfg`（既定でデッドロック検査も有効）・対応表 `tla-mapping.json` が自動生成されます。実際に生成された `ConcurrencyRules_v0.tla` の中身を見てみましょう。

```tla
---- MODULE ConcurrencyRules_v0 ----
EXTENDS Integers
VARIABLES gold, post_open
vars == <<gold, post_open>>

TypeOK ==
  /\ gold \in 0..12
  /\ post_open \in BOOLEAN

Init ==
  /\ gold = 6
  /\ post_open = TRUE

Action_claim ==
  \E amount \in 1..4 :
  /\ (post_open /\ (amount >= 1))
  /\ gold' = (gold + amount)
  /\ UNCHANGED <<post_open>>

Next == \/ Action_claim
Spec == Init /\ [][Next]_vars
Inv_no_gold_duplication == (gold <= 10)
====
```

人間が TLA+ の構文を 1 行も手書きしなくても、ソースコードに同期した統一 Law からそのまま TLC へ渡せる仕様書が立ち上がります。

---

## 4. ステップ③：TLC の反例と通過結果を、元のモデルへ還流する（`tla ingest`）

生成した仕様を **TLC** で検査すると、たとえば `6 → 7 → 11` という反例が見つかります。最初に 1 を受け取った後も `post_open` が真のままなので、さらに 4 を受け取れてしまい、**上限 10 を超えました**。

その TLC ログを、そのまま **`archsig tla ingest`** へ戻します。

```sh
archsig tla ingest \
  --mapping tla_out/tla-mapping.json --tlc-log tlc-ce.log \
  --map maps/vault_conc.archmap --snapshot tla_ce \
  --record-entity VaultConcSchema.TlcCheckRecord -H
```

```text
[REFUTED] tla ingest (h_tla_af14cbf30c5c) — exit 1
Summary: TLC found counterexample violating `ConcurrencyRules.no_gold_duplication` -> snapshot `tla_ce`

Findings (1):
  1. [counterexample / blocking] TLC counterexample violated `ConcurrencyRules.no_gold_duplication` (Inv_no_gold_duplication) (tla_invariant_violated)
     at tlc-ce.log:12-12 [proposed / runtime_observation]
     at tlc-ce.log:22-24 [proposed / runtime_observation]

Next Actions (1):
  - [run_command] archsig verify --snapshot tla_ce
    independently verify original Law against ingested counterexample primitive values
```

面白いのはここです。`tla ingest` は「壊れている」という結論ラベルを押し込むのではなく、**反例状態の原始値（`gold = 11, post_open = true`）を `.archmap` へ書き戻し、ArchSig 自身の `verify` で独立に再検証できる形** にします。実際に `archsig verify --snapshot tla_ce` を叩くと、元の Law のまま違反を再確認できます。

```text
$ archsig verify --snapshot tla_ce --target ConcurrencyRules.no_gold_duplication -H
[REFUTED] verify (h_ver_c738a8402f8b) — exit 1
Summary: 1 invariant violation(s) found on snapshot `tla_ce`: invariant `ConcurrencyRules.no_gold_duplication` violated at w=@tla_ce/w1_ce
```

また、もし指定した探索境界（`gold=0..12`）自体を突き抜ける状態が出た場合も、ArchSig は「ルール違反」と混同せず **`[UNDETERMINED]`（`tla_bound_exceeded`）** を返して境界を広げるよう促します。

```text
[UNDETERMINED] tla ingest (h_tla_14b36ebe5dc0) — exit 2
Summary: TLC exceeded TypeOK bound -> snapshot `tla_bound` (not a Law refutation)
```

では直しましょう。上限を超える受領を防ぎ、加算と同時にポストを閉じます。ところが、このままだと閉じた後に実行できる操作がなく、既定の TLC は `Deadlock reached` と報告します。今回はそこで正常終了なので、閉じた状態でだけ何も変えずに待機できる `done` も用意します。

```text
operation claim(w: Wallet, amount: Z) when w.post_open and amount >= 1 and w.gold + amount <= 10 {
  w.gold' = w.gold + amount;
  w.post_open' = false;
}

operation done(w: Wallet) when not w.post_open {
  w.gold' = w.gold;
}
```

`ConcurrencyRules` の `claim` を上の 2 操作に差し替え、同じ範囲で `tla export` と TLC を再実行します。先ほどの `tla ingest` のログと保存先を `--tlc-log tlc-pass.log`、`--snapshot tla_pass` に変えると、今度は通りました。

```text
[ESTABLISHED] tla ingest (h_tla_7edb21a570f8) — exit 0
Summary: TLC bounded pass (bounded_vars=2) for `ConcurrencyRules_v0` -> snapshot `tla_pass`

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[widen_tla_bounds, add_unbounded_law_proof]
    bounded TLC pass verified only declared bounds; widen bounds or add unbounded Law proof for general claims

Scope: bounded_model_check | backends=[tla_bridge] | bounded=true | verified=true
```

---

## 5. 忘れない規律：有限境界の通過 ≠ 無条件の全称証明

上の出力の `Scope` と `Next Actions` に注目してください。

- **`bounded=true`（有界モデル検査）**: 今回 TLC が確かめたのは、あくまで宣言した有限範囲（`gold = 0..12`, `amount = 1..4`）の中で不変条件違反もデッドロックも起きなかったことです。
- **無条件の全称証明へ勝手に昇格させない**: 範囲を広げれば壊れる可能性は残るため、ArchSig は「指定した境界内での通過」であることを証跡に明記し、必要なら境界を広げるよう促します。

「ツール単体で完結しつつ、必要なときだけ外部の専門検証器を呼び、結果を誠実に還流する」——これが Day 2 から語ってきた SSOT の強みです。

---

## まとめと次回予告：明日はお楽しみ特別企画！

Day 5 から 7 日間にわたってお届けしてきた **実践ユースケース編（UC①〜⑦）** は、これで完結です。

1. **コア 4 日間（Day 5〜8）**: 設計 → 実装・検証・修復 → テスト設計・最適化 → 仕様変更・リファクタを、**ずっと同じ 1 枚の統一 Law** で貫く開発サイクル。
2. **応用 3 日間（Day 9〜11）**: 複数チーム・多言語の並行 PR 合流、仕様書のないレガシーコードへの部分観測とログ復元、そして TLA+ を手書きしないモデル検査。

さて、ここまでマジメなソフトウェア開発の話が 7 日間続きました。明日はちょっと肩の力を抜いた **特別企画** です！

明日の **Day 12「ArchSig Cup『ArchSig、実は手品も作曲もできます』」** では、「ArchSig って、要するに代数幾何電卓やんけ」と気づいてしまった 4 体の AI エージェントが、**ArchSig v0.6.0 本体の変更ゼロ** でカード手品やドラム譜・純正律の作曲に挑んだ結果（ブラウザデモ・試聴音源つき）をお届けします。お楽しみに！

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
