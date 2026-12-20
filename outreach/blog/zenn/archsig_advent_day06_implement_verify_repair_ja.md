---
title: "【UC② 実装・検証・修復】1 枚の Law で実装を観測し、違反を突き止めて直す"
emoji: "🔧"
type: "tech"
topics: ["archsig", "アーキテクチャ", "ai", "コードレビュー", "形式手法"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 6：UC② 実装・検証・修復）
- 想定読者: AI コーディングエージェントに実装を任せつつ、複数ファイルにまたがる仕様違反や AI の読み間違いを確実に潰したい開発者。Day 5 を読んでいなくても単体で読める。
- 読後に届けたいもの:
  1. 設計時に書いた Law をそのまま使い、マスターデータと実装コードにまたがる違反を 1-based 行番号付きで突き止める流れ（record → verify）。
  2. 「静的解析の事実」と「LLM の読解候補」を混ぜずに記録し、食い違いを優先順位付きで人間に渡す仕組み（triage）。
  3. 違反を見つけて終わりにせず、ルールを壊さない最小変更の修復案を算出して事前検算し、実装へ戻すループ（solve → verify --on → 修正 → diff）。
  4. 後半「こんなこともできる」：表面テストをすり抜ける誤差隠蔽ラッパーや、固定バフ×割合バフの適用順序逆転を `--all-words` で最短反例列として検出できること。
-->

> **ArchSig アドベントカレンダー 2026 — Day 6（実践ユースケース②：実装・検証・修復）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。昨日の Day 5 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![あふれる報酬宝箱のバグをマスターデータとコードから最小修復するイメージ](../assets/archsig_advent_day06_cover.png)

AI エージェントに機能実装を任せると、コードは一瞬で出てきます。単体ファイルごとに見れば綺麗に見えることも多いのですが、**マスターデータと計算ロジックを組み合わせた瞬間に経済ルールを破っていたり、AI が分岐条件を読み違えていたりする** ズレは珍しくありません。

> **開発ストーリー（Stage 2／Season 1 開幕直前）**
> 昨日の Day 5 で設計した **Law（`RewardRules`）を 1 文字も書き直さずにそのまま使って**、プランナーが入稿したマスターデータとサーバー実装の食い違いを検証・修復します。全体マップの「**② 実装・検証・修復（Day 6）**」です。

![1枚の統一 Law で貫く開発サイクル（人とAI × ArchSig の2レーン分業）](../assets/archsig_advent_uc_cycle_ja.png)

---

## 1. マスターデータと実装コードを、事実（Atom）として記録する

オンライン RPG の開発では、基本報酬や上限値は **マスターデータ（JSON）** に置き、イベントボーナスやギルド還元の計算は **アプリケーションコード（TypeScript）** に分けるのが一般的です。AI エージェントが次の 2 ファイルを実装してくれました。

```json
// data/season1_rewards.json
{
  "season": 1,
  "daily_cap": 1000,
  "season_budget": 600,
  "base_gold": 700
}
```

```ts
// src/guild_economy.ts
import master from "../data/season1_rewards.json";

export function computeSeasonPayout(isEventActive: boolean) {
  const eventBonus = isEventActive ? 550 : 0;
  const guildTax = 150;
  return master.base_gold + eventBonus - guildTax;
}
```

`data/season1_rewards.json` 単体を見ても、`src/guild_economy.ts` 単体を見ても、構文エラーも型エラーもありません。ところが「プランナーがマスターを入稿したあと、サーバー側にデバッグ用の仮値 `550` が残っていた」といった典型的なすれ違いで両方が合流すると、イベント有効時に `payout_balance`（`700 + 550 - 150 = 1,100 != 1,000`）と `economy_sink`（`550 + 150 = 700 != 600`）の 2 本のルールを同時に破っています。

同梱 SKILL の `archsig-spec-check` は、2 ファイルから読み取った生の事実を `archsig record` で **観測データ（ArchMap: `*.archmap`）** に記録します。このとき、2 つの鉄則があります。

1. **「違反している」という結論は絶対に書かない**（書くのは `base_gold = 700`, `event_bonus = 550` のような生の事実だけ）。
2. **実ファイルの行範囲（`data/season1_rewards.json:2-5` や `src/guild_economy.ts:4-8`）と取得手段（`static_analysis` か `llm_candidate` か）を必ず紐づける**。

記録が終わったら、Day 5 とまったく同じ `RewardRules` で `archsig verify` を実行します。

```sh
archsig verify --snapshot v_design \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[REFUTED] verify (h_ver_06ca3b533373) — exit 1
Summary: 2 invariant violation(s) found on snapshot `v_design`: invariant `RewardRules.payout_balance` violated at p=@v_design/p1

Findings (2):
  1. [violation / blocking] invariant `RewardRules.payout_balance` violated at p=@v_design/p1 (invariant_violated)
     at src/guild_economy.ts:4-8 [observed / static_analysis]
     at data/season1_rewards.json:2-5 [observed / static_analysis]
  2. [violation / blocking] invariant `RewardRules.economy_sink` violated at p=@v_design/p1 (invariant_violated)
     at src/guild_economy.ts:4-8 [observed / static_analysis]
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

**マスターデータと TypeScript コードの両方の行番号を紐づけた状態で**、2 件のルール違反が返りました。同じ入力なら、何度実行しても 1 バイト違わず同じ判定になります。なお、記事では読みやすさのため `-H`（人間向け出力）を付けていますが、`-H` を外すと 1 行 JSON と終了コード（`0`: 通過 / `1`: 違反ブロック / `2`: 情報不足）が返るため、CI や AI エージェントへそのまま組み込めます。

---

## 2. 静的解析と LLM のコード読解が食い違ったら？（`triage`）

実務でよく聞かれるのが、**「もし LLM がコードを読み間違えたらどうするの？」** という疑問です。

ArchSig は、JSON や型情報から確定した事実（`static_analysis`）と、LLM が計算ロジックの分岐を読んで推測した候補（`llm_candidate`）を **絶対に混ぜません**。外部サービス依存や未整備のテスト環境で直接コードを実行しにくい場面で、「マスター設定の静的解析では `base_gold = 800, event_bonus = 400, guild_tax = 200`（整合している）なのに、LLM は `src/guild_economy.ts:4-8` の分岐から `event_bonus = 550` と読んだ」という食い違いが起きたとします。

こんなときは `archsig triage` を実行します。

```sh
archsig triage --snapshot v_impl_conflict \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[REFUTED] triage (h_tri_91f0425dd67d) — exit 1
Summary: triage (v_impl_conflict): refuted (conflicts: 1, candidates: 1)

Findings (2):
  1. [conflict / blocking] minimal conflict among sources: candidate:v_impl_conflict:proposed:llm_code (multisource_conflict)
     at src/guild_economy.ts:4-8 [proposed / llm_candidate]
  2. [conflict / warning] minimal conflict set involves unverified LLM candidate origin(s):
     candidate:v_impl_conflict:proposed:llm_code (conflict_set)
     at src/guild_economy.ts:4-8 [proposed / llm_candidate]
     priority=high_llm_candidate

Next Actions (1):
  - [ask_human: confirm_observation] options=[adopt_source, discard_candidate]
    resolve conflicting provenance sources detected by triage
```

ArchSig は矛盾を引き起こしている最小の組を切り出し、**未確認の LLM 読解候補（`high_llm_candidate`）を最優先で人間が確認すべき箇所** として行番号つきで提示します。人間はコード全体を読み直す必要はなく、`src/guild_economy.ts:4-8` だけを見て「どちらが現実の挙動か」を確定させれば終わりです。

---

## 3. 見つけて終わりにしない — 最小変更の修復案を算出して事前検算する（`solve` → `verify --on` → `diff`）

違反が確定したら、次は直し方です。Linter や普通のチェッカーは「壊れています」と教えて終わりですが、ArchSig は **Day 5 で書いた許容変更（`RewardRules.tune_economy`）** を使って、2 本の経済ルールを同時に満たす修正候補を計算できます。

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

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1, #2, #3, #4, #5, #6, #7]
    multiple valid repair candidates exist; choose one to verify or apply
```

`daily_cap = 1000` と `season_budget = 600` を固定したまま、独立した再評価検算（`verified=true`）を通った候補が複数返ります。たとえば `#3` はマスターデータの `base_gold = 700` と `guild_tax = 150` を触らず、**`src/guild_economy.ts` の `event_bonus` だけを `550 → 450` へ直す 1 箇所変更** で両方のルールを修復できます。

人間が案 `#3` を選んだら、パッチを当てる前にハンドルで事前検算します（ハンドルは手元の実行結果を使ってください）。

```sh
archsig verify --on h_sol_268f83634795#3 \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

事前検算が通ったら `src/guild_economy.ts` を書き換え、新しいスナップショット `v2` を記録して `diff` を取ります。

```sh
archsig diff v_design v2 \
  --target RewardRules.payout_balance --target RewardRules.economy_sink -H
```

```text
[ESTABLISHED] diff (h_dif_d111aa3d2cf8) — exit 0
Summary: diff v_design -> v2: established (changed slots: 1, findings: 3)

Findings (3):
  1. [migration_step / info] changed `p1.event_bonus` (slot_changed)
     detail: after=450, before=550, field=event_bonus, subject=p1
  2. [migration_step / info] invariant `RewardRules.payout_balance` now established (invariant_fixed)
  3. [migration_step / info] invariant `RewardRules.economy_sink` now established (invariant_fixed)
```

1 箇所の修正で 2 本の不変条件がともに `invariant_fixed` へ回復したことが確認できました。

---

## 4. こんなこともできる：権限チェック、バフ適用順のズレ、誤差隠蔽の摘発

単なる数値の足し算チェックにとどまらず、同じ Law の延長で **「単体テストは通るのに緊急メンテ行きになる」** 実装バグや、**数値を使わない権限・構造ルール** も一緒に守れます。

### ① 数値以外のルール（権限・状態タグ・依存）も同じ 1 枚の Law で守る

たとえば「ギルド還元率を変更できるのは承認済みの運営管理者（`Role.Admin`）だけ」といった権限ルールも、数値計算を 1 行も使わず `data` 型でそのまま書けます。

```text
data Role "操作者の権限" { Player "一般"; GuildMaster "ギルド長"; Admin "運営管理者"; }

invariant required only_admin_edits_tax(a: TaxEditAction) {
  a.actor_role == Role.Admin and a.approved == true
}
```

`GuildMaster` が未承認で変更しようとしたスナップショットを `verify` にかけると、数値ルールとまったく同じ形式で違反と行番号が返ります（`invariant GovernanceRules.only_admin_edits_tax violated at a=@v0/act1`）。

### ② バフ適用順のズレ（「レイドボスがワンパンで倒されて緊急メンテ」）を自動検出

オンライン RPG の戦闘計算でよくある **「固定値バフ（`+100`）と割合バフ（`×1.5`）の適用順序バグ」** も見抜けます。初期値 `200` に対し、`割合 → 固定` なら `200 × 1.5 + 100 = 400` で想定通りですが、順番が逆転して `固定 → 割合` になると `(200 + 100) × 1.5 = 450` に跳ね上がります。

`BuffOrderRules` のように各操作の遷移を Law に書いて `archsig verify --all-words` を実行すると、どの順序で呼んだときに破綻するかを最短反例列として自動抽出します（出力の `finite-control safe scheme` は「有限の状態分岐だけで閉じる安全領域」を意味します）。

```sh
archsig verify --snapshot v_buff \
  --target BuffOrderRules.expected_final_atk \
  --all-words --entity QuestVaultSchema.BuffCalc -H
```

```text
[REFUTED] verify (h_ver_146e744e5674) — exit 1
Summary: finite-control safe scheme refuted on `QuestVaultSchema.BuffCalc` (shortest counterexample word found across 4 location(s), m0=2)

Findings (1):
  1. [counterexample / blocking] 初期状態 `b1` で最短反例語 [apply_fixed -> apply_pct] を検出 (safe_scheme_counterexample_word)
     at src/buff_order.ts:2-3 [observed / static_analysis]
```

同様に、UI 表示側で `Math.abs(diff) <= 1 ? 0 : diff` のように 1 G の丸め誤差を握り潰すラッパーが入っていて表面テストが 100% 緑になっていても、内部の保存則 Law を当てれば即座に違反を炙り出せます。また、複数の AI エージェントが読解結果を出し合って多数決で誤読側が優勢になっても、業務 Law を挟んだ `triage` なら矛盾を引き起こしている最小の組み合わせから正しい情報源を切り出せます。

---

## 5. このワークフローの適用範囲

- **モデル上の検算と実コード確認の区別**: `solve` が返す `verified=true` は、あくまで「モデル上で検査対象にした制約を満たす」ことの確認です。実コードへパッチを当てた後は、必ずテスト実行と再観測による `verify` で現実のコードと突き合わせます。
- **テストコードは観測しない**: `observed` として記録するのは本番の実装コードだけです。テスト用のモックや仮値を混ぜないことで、観測のノイズを防ぎます。

---

## まとめと次回予告

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-spec-check`
- **AI への 1 文**: 「マスターデータと実装コードの食い違いを `archsig-spec-check` で検証して、最小変更の修正案を出して」
- **最初に見る出力**: `verify` の実ファイル行番号、`triage` の `high_llm_candidate`、`solve` の修正候補

今日は開発サイクルの **② 実装・検証・修復** として、Day 5 で書いた 1 枚の Law をそのまま使い、

1. `verify` でマスターデータと TypeScript コードにまたがる違反を行番号つきで突き止め、
2. `triage` で静的解析と LLM 読解の食い違いを最小セットに絞り、
3. `solve` → `verify --on` → `diff` で 2 本のルールを同時に直す最小修復を回し、さらにバフの適用順序によるバグまで検出する

という AI 協働ループを回しました。

実装が緑になったところで、次に待っているのは **テストと PR レビュー** です。AI が張り切ってテストを大量に書いてくれた結果、CI が重くなってしまったらどうするか？

明日の **Day 7「【UC③ テスト設計・最適化】AI が書いたテストで CI が重い。どこまでまとめてもバグを見逃さないか？」** では、同じ報酬ポストの「一括受領」を題材に、バグを見逃さずにテストを束ねる計算手順と、実行順序の競合まで 1 整数から分離するテクニックを紹介します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
