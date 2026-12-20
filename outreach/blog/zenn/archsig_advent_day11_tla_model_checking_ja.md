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
- 想定読者: 並行アクセスやタイムアウト・リトライのバグ（レースコンディション・二重付与・デッドロック）を潰したいエンジニア、TLA+ に興味はあるが手書き・二重管理が重いと感じている開発者。
- 読後に届けたいもの:
  1. ArchSig の計算核で扱える範囲と、TLA+（TLC）へ委ねる境界をツール自身が自動検知する仕組み（verify --all-words）。
  2. リース期限切れとリトライが絡むリアルな報酬受領ワーカーの統一 Law から、.tla / .cfg / 対応表を自動導出し（tla export）、二重管理ゼロでモデル検査を回せる体験。
  3. TLC の反例トレースや有限境界内での通過結果を元の ArchMap へ原始値として還流し（tla ingest）、有限検査（bounded=true）と無条件の全称証明を混同しない規律。
  4. 後半「こんなこともできる」：デッドロック検査を素通りする「操作はできるのにクリアできない詰み」と、静的 verify / solve に合格したバランス調整パッチが 4 手でゲーム経済を枯渇させる動的崩壊。
-->

> **ArchSig アドベントカレンダー 2026 — Day 11（実践ユースケース⑦：並行処理・状態遷移）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。実践ユースケース編の最終回です。昨日までの記事を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![スマホとPCの2端末から報酬を二重に受け取るバグをTLA+で捉えるイメージ](../assets/archsig_advent_day11_cover.png)

Day 2（思想編）で、こんなお話をしました。

> 「TLA+ は並行処理やデッドロックの網羅探索で圧倒的に強力。ただ、独立した `.tla` ファイルを手書きしてコードと二重管理するのが重すぎた。ソースコードを SSOT にする ArchSig なら、必要なときだけ `.tla` を自動生成して結果だけを還流できる」

今日はその予告を回収する回です（**開発ストーリー Stage 7／大型イベント初日 18:00・高負荷障害**）。**TLA+ を 1 行も手書きせず**、大型イベント開始直後の高負荷時にオンライン RPG の報酬受領ワーカーで起きる **「リース期限切れ＋リトライによるゴールド二重付与バグ」** をモデル検査で仕留めます。

```mermaid
sequenceDiagram
  participant AI as AIエージェント (SKILL)
  participant AS as ArchSig (統一 Law)
  participant TLC as TLC (TLA+ 検査器)
  AI->>AS: verify --all-words
  AS-->>AI: [UNDETERMINED] + Next Actions: run_tla
  AI->>AS: tla export (.tla / .cfg 自動生成)
  AI->>TLC: モデル検査を実行
  TLC-->>AI: 反例トレース (tlc-ce.log)
  AI->>AS: tla ingest -> verify (元 Law で独立再検証)
```

---

## 1. 今回の現場：リース期限切れとリトライが噛み合う二重付与バグ

本番のバックエンドで本当に厄介なのは、ステージング環境の低負荷テストでは一度も再現しないのに、**大型イベント開始（18:00）やメンテ明けの DB スパイクで処理が一時遅延した瞬間だけ**、2 端末からの連打や自動リトライがサーバー側のロックのリース期限切れと噛み合って起きる二重付与です。

報酬受領ワーカー（`src/claim_worker.ts`）は次の 4 つの状態を持ちます（初期状態：`gold = 6`, `lease_ttl = 0`, `worker_active = false`, `retry_queued = false`）。

- `start_claim`: ワーカーを開始し、ロックのリース残り時間 `lease_ttl = 2` をセットする。
- `tick_timeout`: 処理が長引いて `lease_ttl` が 1 ずつ減る。
- `requeue_on_timeout`: `lease_ttl == 0` になったのを見て監視側がタイムアウトと判断し、リトライ（`retry_queued = true`）を積む。**しかし、元のワーカー（`worker_active`）が生きたまま残っている。**
- `finish_primary` / `finish_retry`: 元のワーカーとリトライ側がそれぞれ完了し、`amount`（`3〜4 G`）を所持金へ加算する。

これを普段通り統一 Law で書きます。「TLA+ の代わりに Law を手書きするのでは？」と思うかもしれませんが、TLA+ 専用の別ファイルを二重管理する必要はありません。**Day 5〜8 で使い続けてきた同じ 1 枚の統一 Law** に AI の同梱 SKILL がコードから操作定義を追記するだけで、静的検証・修復・TLA+ 検査まで一気通貫します。

```text
law LeaseClaimRules using WorkerConcSchema {
  invariant required no_double_grant(w: ClaimWorker) {
    w.gold <= 10
  }

  operation start_claim(w: ClaimWorker) when not w.worker_active and not w.retry_queued {
    w.worker_active' = true;
    w.lease_ttl' = 2;
  }

  operation tick_timeout(w: ClaimWorker) when w.worker_active and w.lease_ttl >= 1 {
    w.lease_ttl' = w.lease_ttl - 1;
  }

  operation requeue_on_timeout(w: ClaimWorker) when w.worker_active and w.lease_ttl == 0 and not w.retry_queued {
    w.retry_queued' = true;
  }

  operation finish_primary(w: ClaimWorker, amount: Z) when w.worker_active and amount >= 1 {
    w.gold' = w.gold + amount;
    w.worker_active' = false;
  }

  operation finish_retry(w: ClaimWorker, amount: Z) when w.retry_queued and amount >= 1 {
    w.gold' = w.gold + amount;
    w.retry_queued' = false;
  }
}
```

`lease_ttl >= 1` や `amount >= 1` といった数値比較ガードを含む 5 つの状態遷移が絡み合っています。

---

## 2. ステップ①：「ここは TLA+ の出番」を ArchSig 自身が検知する

まずは普段通り、`archsig verify --all-words` で「どの順番で状態遷移しても `no_double_grant`（`gold <= 10`）が壊れないか」を聞いてみます。

```sh
archsig verify --snapshot v0 \
  --target LeaseClaimRules.no_double_grant \
  --all-words --entity WorkerConcSchema.ClaimWorker -H
```

```text
[UNDETERMINED] verify (h_ver_13c80954f9bd) — exit 2
Summary: guarded operation(s) [LeaseClaimRules.finish_primary, LeaseClaimRules.finish_retry,
  LeaseClaimRules.requeue_on_timeout, LeaseClaimRules.tick_timeout]
  depend on unbounded numeric/non-finite state in guard or branch;
  uniform word-length bound does not exist (Prop 24.7)

Next Actions (1):
  - [run_tla] archsig tla export --snapshot v0 --law-module LeaseClaimRules --out .archsig/tla/run1 --create-parents
    guarded operation requires TLA+ bounded model checking
```

同じ `when` ガードでも、`Bool` や有限の列挙型だけなら Day 6 のバフ順序検査のように純 Rust エンジンが直接判定します。一方、**数値比較ガード（`lease_ttl >= 1`, `amount >= 1`）** が入った瞬間だけ、SHIGURE エンジンは「一様な有限手数チェックでは言い切れない」と自分で判断し、誤魔化さずに **`[UNDETERMINED]`** と **`archsig tla export` のコマンド案内** を返します。

```text
👤 人間：「イベント初日の高負荷時に、報酬受領ワーカーで二重付与が起きないか確かめて」
🤖 AI（archsig-observe）：`verify --all-words` を実行
🛡️ ArchSig：`[UNDETERMINED]` + `Next Actions: [run_tla] archsig tla export ...`
🤖 AI：「数値ガードを含むため TLA+ へ自動エクスポートして TLC で網羅探索します」
```

---

## 3. ステップ②：統一 Law から TLA+ 仕様を自動生成する（`tla export`）

案内された通り、状態の範囲（`gold=0..14`, `lease_ttl=0..2`, `amount=3..4`）だけを指定して `archsig tla export` を叩きます。

```sh
archsig tla export --law-module LeaseClaimRules --snapshot v0 \
  --bound gold=0..14 --bound lease_ttl=0..2 \
  --param finish_primary.amount=3..4 --param finish_retry.amount=3..4 \
  --out tla_out --overwrite -H
```

```text
[ESTABLISHED] tla export (h_tla_aacb574935e5) — exit 0
Summary: exported TLA+ module `LeaseClaimRules_v0` (4 variables, 5 actions, 1 invariants, finite_model_bounded)
```

これだけで、`tla_out/` の中に `.tla`・`.cfg`（既定でデッドロック検査も有効）・対応表 `tla-mapping.json` が自動生成されます。実際に生成された `LeaseClaimRules_v0.tla` の一部を見てみましょう。

```tla
---- MODULE LeaseClaimRules_v0 ----
EXTENDS Integers
VARIABLES gold, lease_ttl, retry_queued, worker_active
vars == <<gold, lease_ttl, retry_queued, worker_active>>

TypeOK ==
  /\ gold \in 0..14
  /\ lease_ttl \in 0..2
  /\ retry_queued \in BOOLEAN
  /\ worker_active \in BOOLEAN

Action_requeue_on_timeout ==
  /\ ((worker_active /\ (lease_ttl = 0)) /\ (~(retry_queued)))
  /\ retry_queued' = TRUE
  /\ UNCHANGED <<gold, lease_ttl, worker_active>>

Action_finish_primary ==
  \E amount \in 3..4 :
  /\ (worker_active /\ (amount >= 1))
  /\ gold' = (gold + amount)
  /\ worker_active' = FALSE
  /\ UNCHANGED <<lease_ttl, retry_queued>>
...
Inv_no_double_grant == (gold <= 10)
====
```

人間が TLA+ の構文を 1 行も手書きしなくても、4 変数・5 アクションの本格的なモデル検査仕様がソースコードと同期した状態で立ち上がります。

---

## 4. ステップ③：TLC の反例と通過結果を、元のモデルへ還流する（`tla ingest`）

生成した仕様を **TLC** で検査すると、7 ステップの反例トレース（`start_claim → tick_timeout × 2 → requeue_on_timeout → finish_primary(gold=9) → finish_retry(gold=12)`）が見つかります。リース切れでリトライが積まれた後も元ワーカーが生き残っていたため、両方が完了して **上限 `10` を超えました**。

その TLC ログを、そのまま **`archsig tla ingest`** へ戻します。

```sh
archsig tla ingest \
  --mapping tla_out/tla-mapping.json --tlc-log tlc-ce.log \
  --map maps/worker.archmap --snapshot tla_ce -H
```

```text
[REFUTED] tla ingest (h_tla_d6a8e491d801) — exit 1
Summary: TLC found counterexample violating `LeaseClaimRules.no_double_grant` -> snapshot `tla_ce`

Findings (1):
  1. [counterexample / blocking] TLC counterexample violated `LeaseClaimRules.no_double_grant` (Inv_no_double_grant) (tla_invariant_violated)
     at tlc-ce.log:4-4 [proposed / runtime_observation]
     at tlc-ce.log:42-46 [proposed / runtime_observation]

Next Actions (1):
  - [run_command] archsig verify --snapshot tla_ce
    independently verify original Law against ingested counterexample primitive values
```

面白いのはここです。`tla ingest` は「壊れている」という結論ラベルを押し込むのではなく、**反例状態の原始値（`gold = 12, lease_ttl = 0, worker_active = false, retry_queued = false`）を `.archmap` へ書き戻し、ArchSig 自身の `verify` で独立に再検証できる形** にします。実際に `archsig verify --snapshot tla_ce` を叩くと、元の Law のまま違反を再確認できます。

```text
$ archsig verify --snapshot tla_ce --target LeaseClaimRules.no_double_grant -H
[REFUTED] verify (h_ver_6617b05ba0c6) — exit 1
Summary: 1 invariant violation(s) found on snapshot `tla_ce`: invariant `LeaseClaimRules.no_double_grant` violated at w=@tla_ce/w1_ce
```

また、もし指定した探索境界（`gold=0..14`）自体を突き抜ける状態が出た場合も、ArchSig は「ルール違反」と混同せず **`[UNDETERMINED]`（`tla_bound_exceeded`）** を返して境界を広げるよう促します。

では、冪等キー（すでに付与済みなら加算をスキップし、リトライ起動時に旧リースを失効させるガード）を Law と実装へ入れて同じ範囲で `tla export` → TLC → `tla ingest` を再実行すると、今度は通過します。

```text
[ESTABLISHED] tla ingest (h_tla_87bbb50ab3d1) — exit 0
Summary: TLC bounded pass (bounded_vars=4) for `LeaseClaimRules_v0` -> snapshot `tla_pass`

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[widen_tla_bounds, add_unbounded_law_proof]
    bounded TLC pass verified only declared bounds; widen bounds or add unbounded Law proof for general claims

Scope: bounded_model_check | backends=[tla_bridge] | bounded=true | verified=true
```

---

## 5. こんなこともできる：「デッドロックではない詰み」と「善意のパッチによる資源ループ枯渇」

状態遷移と TLA+ 連携を同じ Law の上で回せるようになると、通常のテストやデッドロック検査すら素通りする 2 つの難敵にも手が届きます。

### ① デッドロック検査を素通りする「操作はできるのにクリアできない詰み」

アクション RPG のダンジョン（水位スイッチ＋消費型の小さな鍵）や、課金フローの袋小路では、**「部屋を歩き回ったりスイッチを切り替えたりする操作は無限にできる（デッドロックではない）のに、二度とゴールへ到達できなくなる詰み」** が起きます。通常の `CHECK_DEADLOCK` は操作が残っているため違反を検出できません。ArchSig では、`verify --all-words` を 2 段階（「ゴール不能な詰み領域を抽出 → その領域に入らないことを不変条件として検証」）で回すことで、有限制御の範囲なら何手操作しても詰みに陥らないかを判定し、`solve` で「どの扉を双方向にすれば詰みが消えるか」まで導出できます。

### ② 静的 `verify` も `solve` も 100% 合格した「善意のパッチ」が 4 手で資源循環を枯渇させる

資源の総量が厳密に保存されるゲーム内経済・循環モデルで、過剰な素材を削る最小コスト修復を `solve` に求めると、静的な `verify --on` に 100% 合格するパッチが返ることがあります。ところが、実コードへ書き込む前にその修復ハンドルをそのまま **`archsig tla export --on h_sol_...#0`**（Day 4 で紹介したハンドル連携）へ流して状態探索を回すと、総量は 1 ミリも破れていないのに 4 手後に回復不能な沈殿槽へ全資源が吸い込まれて循環が二度と戻らなくなる逆説が見つかります。

| ステップ | 循環側の資源（回復に 2 以上必要） | 回収役などその他 | 沈殿槽（回収不能） | 合計（保存則） |
| --- | ---: | ---: | ---: | ---: |
| 初期（静的 `verify` ✅ 合格パッチ） | `3` | `4` | `5` | `12` |
| Step 2（回収役が増殖し循環側を消費） | `2` | `3` | `7` | `12` |
| **Step 4（循環が完全枯渇・復帰不能）** | **`0`** | **`0`** | **`12`** | **`12`** |

こうした動的崩壊も TLA+ 連携で事前に反証し、資源が減りすぎないための安全条件を 1 本 Law へ足すだけで、静的 `solve` 側から危険な修復候補を丸ごと排除できます。

---

## 6. 忘れない規律：有限境界の通過 ≠ 無条件の全称証明

通過時の出力にある `Scope` と `Next Actions` に注目してください。

- **`bounded=true`（有界モデル検査）**: 今回 TLC が確かめたのは、あくまで宣言した有限範囲（`gold = 0..14`, `lease_ttl = 0..2`, `amount = 3..4`）の中で不変条件違反もデッドロックも起きなかったことです。
- **無条件の全称証明へ勝手に昇格させない**: 範囲を広げれば壊れる可能性は残るため、ArchSig は「指定した境界内での通過」であることを証跡に明記し、必要なら境界を広げるよう促します。

「ツール単体で完結しつつ、必要なときだけ外部の専門検証器を呼び、結果を誠実に還流する」——これが Day 2 から語ってきた SSOT の強みです。

---

## まとめと次回予告：明日はお楽しみ特別企画！

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-observe` ＋ `archsig-spec-check`
- **AI への 1 文**: 「この並行処理の状態遷移を検証して、必要なら TLA+ へ自動エクスポートしてモデル検査まで回して」
- **最初に見る出力**: `[UNDETERMINED]` → `run_tla` の自動案内と、`tla ingest` の `bounded=true`

Day 5 から 7 日間にわたってお届けしてきた **実践ユースケース編（UC①〜⑦）** は、これで完結です。

1. **コア 4 日間（Day 5〜8）**: 設計 → 実装・検証・修復 → テスト設計・最適化 → 仕様変更・リファクタを、**ずっと同じ 1 枚の統一 Law** で貫く開発サイクル。
2. **応用 3 日間（Day 9〜11）**: 複数チーム・多言語の並行 PR 合流、仕様書のないレガシーコードへの部分観測とログ復元、そして TLA+ を手書きしないモデル検査。

さて、ここまでマジメなソフトウェア開発の話が 7 日間続きました。明日はちょっと肩の力を抜いた **特別企画** です！

明日の **Day 12「ArchSig Cup『ArchSig、実は手品も作曲もできます』」** では、「ArchSig って、要するに代数幾何電卓やんけ」と気づいてしまった 4 体の AI エージェントが、**ArchSig v0.6.0 本体の変更ゼロ** でカード手品やドラム譜・純正律の作曲に挑んだ結果（ブラウザデモ・試聴音源つき）をお届けします。お楽しみに！

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
