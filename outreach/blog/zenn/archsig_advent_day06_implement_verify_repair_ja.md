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
- 想定読者: AI コーディングエージェントに実装を任せつつ、仕様違反や AI の読み間違いを確実に潰したい開発者。Day 5 を読んでいなくても単体で読める。
- 読後に届けたいもの:
  1. 設計時に書いた Law をそのまま使い、実装コードの違反を 1-based 行番号付きで突き止める流れ（record → verify）。
  2. 「静的解析の事実」と「LLM の読解候補」を混ぜずに記録し、食い違いを優先順位付きで人間に渡す仕組み（triage）。
  3. 違反を見つけて終わりにせず、ルールを壊さない最小変更の修復案を算出して実装へ戻すループ（solve → 修正 → 再 verify）。
-->

> **ArchSig アドベントカレンダー 2026 — Day 6（実践ユースケース②：実装・検証・修復）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。昨日の Day 5 を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![あふれる報酬宝箱のバグをマスターデータとコードから最小修復するイメージ](../assets/archsig_advent_day06_cover.png)

AI エージェントに機能実装を任せると、コードは一瞬で出てきます。でもレビューしてみると、「定数の合計が上限を超えている」「AI が仕様の解釈を少し取り違えている」といったズレが紛れ込むことは珍しくありません。

昨日の Day 5 では、オンライン RPG の報酬ポスト（QuestVault）の設計ルールを 1 枚の **Law（`RewardRules`）** にまとめました。今日は、**その Law を 1 文字も書き直さずにそのまま使って**、AI が書いた実装の検証・食い違いの整理・修復までを回します。

![1枚の統一 Law で貫く開発サイクル（人とAI × ArchSig の2レーン分業）](../assets/archsig_advent_uc_cycle_ja.png)

**今日の現在地は「② 実装・検証・修復（Day 6）」** です。

---

## 1. マスターデータと実装を、事実（Atom）として記録する

ゲーム開発では、報酬額や上限値をコードに直書きせず、**マスターデータ（JSON や CSV）** に外出しするのが一般的です。AI エージェントがマスターデータ `data/season1_rewards.json` と、それを読み込む `src/reward_post.ts` を実装してくれました。

```json
{
  "season": 1,
  "daily_cap": 1000,
  "base_gold": 600,
  "bonus_gold": 500
}
```

```ts
// src/reward_post.ts
import master from "../data/season1_rewards.json";

export function claimAll(isEventActive: boolean): number {
  const bonus = isEventActive ? master.bonus_gold : 0;
  return master.base_gold + bonus;
}
```

マスターデータ側で `base_gold: 600` と `bonus_gold: 500` を設定したため、イベント有効時に合計が `1,100 G` となり、上限 `1,000 G` を超えてしまっています。

同梱 SKILL の `archsig-spec-check` は、マスターデータと実装コードから読み取った事実を `archsig record` で **観測データ（ArchMap: `*.archmap`）** に記録します。このとき、2 つの鉄則があります。

1. **「違反している」という結論は絶対に書かない**（書くのは `base_gold = 600` のような生の事実だけ）。
2. **実ファイルの行範囲（`data/season1_rewards.json:2-5` や `src/reward_post.ts:4-7`）と取得手段（`static_analysis` か `llm_candidate` か）を必ず紐づける**。

記録が終わったら、Day 5 とまったく同じ `RewardRules` で `archsig verify` を実行します。

```sh
archsig verify --snapshot v_design --target RewardRules.within_cap -H
```

```text
[REFUTED] verify (h_ver_c1f67881923e) — exit 1
Summary: 1 invariant violation(s) found on snapshot `v_design`: invariant `RewardRules.within_cap` violated at p=@v_design/p1

Findings (1):
  1. [violation / blocking] invariant `RewardRules.within_cap` violated at p=@v_design/p1 (invariant_violated)
     at data/season1_rewards.json:2-5 [observed / static_analysis]
```

「上限ルール `RewardRules.within_cap` に違反している」という判定と、該当するマスターデータの行（`data/season1_rewards.json:2-5`）が返りました。同じ入力なら、何度実行しても 1 バイト違わず同じ判定が返ります。

---

## 2. マスターデータの静的解析と LLM のコード読解が食い違ったら？（`triage`）

実務でよく聞かれるのが、**「もし LLM がコードを読み間違えたらどうするの？」** という疑問です。

ArchSig は、JSON や型チェッカから機械確定した事実（`static_analysis`）と、LLM が計算ロジックの分岐を読んで推測した候補（`llm_candidate`）を **絶対に混ぜません**。たとえば「マスターデータの静的解析では `bonus_gold = 400` なのに、LLM は `src/reward_post.ts` の分岐文脈から `bonus_gold = 500` と読んだ」という食い違いが起きたとします。

こんなときは `archsig triage` を実行します。

```sh
archsig triage --snapshot v_impl_conflict --target RewardRules.within_cap -H
```

```text
[REFUTED] triage (h_tri_15de1fa3d62d) — exit 1
Summary: triage (v_impl_conflict): refuted (conflicts: 1, candidates: 1)

Findings (3):
  1. [conflict / blocking] minimal conflict among sources: candidate:v_impl_conflict:proposed:llm_post (multisource_conflict)
     at src/reward_post.ts:4-7 [proposed / llm_candidate]
  2. [conflict / warning] minimal conflict set involves unverified LLM candidate origin(s): ...
     priority=high_llm_candidate
  3. [conflict / warning] minimal candidate support requires verification: cand_0_sa_master (support_candidate)
     at data/season1_rewards.json:2-5 [observed / static_analysis]

Next Actions (1):
  - [ask_human: confirm_observation] options=[adopt_source, discard_candidate]
    resolve conflicting provenance sources detected by triage
```

ArchSig は矛盾を引き起こしている最小の組を切り出し、**未確認の LLM 読解候補（`high_llm_candidate`）を最優先で人間が確認すべき箇所** として行番号つきで提示します。人間はコード全体を読み直す必要はなく、`src/reward_post.ts:4-7` と `data/season1_rewards.json:2-5` だけを見比べて「どちらが現実の挙動か」を確定させれば終わりです。

---

## 3. 見つけて終わりにしない — 最小変更の修復案を算出する（`solve`）

違反が確定したら、次は直し方です。Linter や普通のチェッカーは「壊れています」と教えて終わりですが、ArchSig は **Day 5 で書いた許容変更（`RewardRules.tune_reward`）** を使って、ルールを壊さない修正候補をそのまま計算できます。

```sh
archsig solve --change RewardRules.tune_reward \
  --snapshot v_design --target RewardRules.within_cap -H
```

```text
[ESTABLISHED] solve (h_sol_c29bf6f2ff9d) — exit 0
Summary: RewardRules.tune_reward: exact Q affine solution(s) found

Candidates (8):
  #0: [repair] db=-100, dn=0 (cost=4)
     changes: p1.base_gold=500, p1.bonus_gold=500
  #1: [repair] db=-101, dn=1 (cost=4)
     changes: p1.base_gold=499, p1.bonus_gold=501
  ...

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1, ...]
    multiple valid repair candidates exist; choose one to verify or apply
```

`cap_gold = 1000` を固定したまま、基本報酬を `-100`（`500 G`）にしてボーナス `500 G` を保つ案 `#0` などが、独立した再評価検算（`verified=true`）を通った状態で返ってきます。

AI エージェントはこの候補を人間に提示し、人間が選んだ案を **パッチ適用前に `archsig verify --on h_sol_c29bf6f2ff9d#0` で事前検算** します。

```sh
archsig verify --on h_sol_c29bf6f2ff9d#0 --target RewardRules.within_cap -H
```

```text
[ESTABLISHED] verify (h_ver_9bb6f71c6522) — exit 0
Summary: all 1 invariant(s) established on `v_design` (1 assignment tuple(s) checked)
```

事前検算が通ったら `data/season1_rewards.json` を書き換え、新しいスナップショット `v2` を記録します。Day 5 の比較用に置いた `AltRewardRules` もあるので、ここでは採用した案の `within_cap` に絞ります。

```sh
archsig diff v_design v2 --target RewardRules.within_cap -H
```

`invariant_fixed` が出れば、上限ルールの違反が解消したことを確認できます。

---

## 4. こんなこともできる：数値の上限だけでなく、構造ルールも 1 枚の Law で守る

今回は分かりやすくゴールド上限の数値ルールを例にしましたが、同じ Law DSL で次のような **ゲーム特有の構造ルール** も一緒に守れます。

- **条件つきルール（`when`）**: 「イベント開催中だけ適用する」のように前提を書くと、対象外のクエストはエラーではなく `not_applicable` として区別され、誤検出を防げます。
- **依存グラフ・レイヤー規約（`forall` / `arrow`）**: 「チュートリアルより先にボス討伐が解放される逆転依存を禁止する」「ドメイン層からインフラ層への直接依存を禁止する」といった有向グラフの整合性も、まったく同じ `verify` / `solve` で扱えます。

---

## 5. このワークフローの適用範囲

- **モデル上の検算と実コード確認の区別**: `solve` が返す `verified=true` は、あくまで「記述した Law のモデル上で全制約を満たす」ことの確認です。実コードへパッチを当てた後は、必ずテスト実行と再観測による `verify` で現実のコードと突き合わせます。
- **テストコードは観測しない**: `observed` として記録するのは本番の実装コードだけです。テスト用のモックや仮値を混ぜないことで、観測のノイズを防ぎます。

---

## まとめと次回予告

今日は開発サイクルの **② 実装・検証・修復** として、Day 5 で書いた 1 枚の Law をそのまま使い、

1. `verify` で実装の違反を行番号つきで突き止め、
2. `triage` で静的解析と LLM 読解の食い違いを最小セットに絞り、
3. `solve` で上限を壊さない修復案を算出して実装へ戻す

という AI 協働ループを回しました。

実装が緑になったところで、次に待っているのは **テストと PR レビュー** です。AI が張り切ってテストを大量に書いてくれた結果、CI が重くなってしまったらどうするか？

明日の **Day 7「【UC③ テスト設計・最適化】AI が書いたテストで CI が重い。どこまでまとめてもバグを見逃さないか？」** では、同じ報酬ポストの「一括受領」を題材に、バグを見逃さずにテストを束ねる計算手順を紹介します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
