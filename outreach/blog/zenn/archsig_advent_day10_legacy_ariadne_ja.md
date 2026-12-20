---
title: "【UC⑥ レガシー適用】仕様書のないレガシーコードに挑む（アリアドネの幾何）"
emoji: "🧶"
type: "tech"
topics: ["archsig", "レガシーコード", "アーキテクチャ", "ai", "形式手法"]
published: false
---

<!--
執筆メモ（docs/outreach/guideline.md 第 1 節）
- 記事の種類: 実務記事（ArchSig アドベントカレンダー 2026 Day 10：UC⑥ レガシー適用）
- 想定読者: 仕様書のない大規模レガシーコードの改修や調査に頭を悩ませている開発者。Day 5〜9 を読んでいなくても単体で読める。
- 読後に届けたいもの:
  1. レガシーコードを最初から全部読む必要はなく、未観測（missing）のまま verify して「語れないことは undetermined と返す」規律と、次に確認すべき最小箇所の算出（plan-obs --from）。
  2. 仕様の解釈が複数に割れたとき、最も安いコストで仮説を切り分ける適応的観測計画（plan-obs --interpretation --adaptive）。
  3. ソースを追いにくいブラックボックス処理を、実行ログ（トレース）から最小の状態遷移モデルとして復元する手順（plan-obs --from-trace）と HTML 可視化（archsig-visualize）の活用。
-->

> **ArchSig アドベントカレンダー 2026 — Day 10（実践ユースケース⑥：レガシー適用）**
> 12/12〜12/25 の全 14 日間で、アーキテクチャ検証 CLI **ArchSig v0.6.0** を紹介しています。昨日までの記事を読んでいなくても、この記事単体で読めます。
> ArchSig の概要やドキュメントは [公式サイト（iroha1203.dev/archsig）](https://iroha1203.dev/archsig/) もあわせてご覧ください。

![霧のレガシー迷宮でアリアドネの糸を頼りに1箇所だけを照らすエンジニアとロボ](../assets/archsig_advent_day10_cover.png)

「新規開発なら Law を書けるかもしれない。でも、うちの現場にあるのは **5 年前に書かれた仕様書のないレガシーコード** なんだよ……」

現場で一番多いのがこの声です。数万行の秘伝のタレを前に、「まず全部読んでモデル化しましょう」と言われても現実的ではありません。

> **開発ストーリー（Stage 6／運営 5 年目・初期コードの秘伝のタレ）**
> ArchSig が目指したのは、迷宮の地図を全部描き切ってから歩き出すことではなく、**いま見えている足元から「次にどこを 1 箇所だけ調べれば結論が出るか」を計算するアリアドネの糸** です（Day 4 で見た「迷宮を局所から解く」発想を、今度はコードを読む順番に適用します）。

---

## 1. 今回の現場：5 年分のパッチが堆積した「旧ダメージ計算＆バフ重複エンジン」

オンライン RPG の初期シーズンから継ぎ足され続けた旧戦闘エンジン（複数ファイル・数万行規模）があります。仕様書はなく、計算結果が別モジュールのイベント補正や旧パッチ定数をまたいで決まるため、最初から全行を読み切るのは現実的ではありません。

まずは入口モジュール（`combat/damage_pipeline.py`）だけを見て分かった `base_atk = 100` を記録し、イベント倍率・装備補正・VIP 枠・`hidden_buff`・実行時フラグ `aura_mode` など別ファイルに散っている 10 以上の項目は **未観測（`missing`）のまま** にします。いま知りたいのは **「基礎攻撃力 + 隠しバフボーナスが上限 150 以内に収まっているか（`BuffRules.damage_capped`）」** だけです。

実際、この「未観測のまま始めて必要箇所だけ読む」アプローチを実在の Python OSS（`rq/rq`、`12,364` 行）へ適用した検証でも、`plan-obs --adaptive` が調査対象をわずか **`52` 行（全体の `0.42%`）** に絞り込んで結論を確定できています。

---

## 2. 計算①：全部読まずに検証し、「次に読む 1 箇所」を聞く（`verify` → `plan-obs --from`）

ArchSig は、未観測の値を `0` や `false` で勝手に埋めません。分かっている `base_atk = 100` だけを記録し、`hidden_buff = missing` のまま `archsig verify` を実行します。

```sh
archsig verify --snapshot v_partial --target BuffRules.damage_capped -H
```

```text
[UNDETERMINED] verify (h_ver_831e3d87e767) — exit 2
Missing Slots (1):
  - @v_partial/c1 . hidden_buff (Z)

Next Actions (2):
  - [run_command] archsig plan-obs --from h_ver_831e3d87e767
    plan minimal observations to resolve missing dependencies
```

判定は **`[UNDETERMINED]`（判定不能、exit `2`）**。続けて、案内された通りに `plan-obs --from` を実行します。

```sh
archsig plan-obs --from h_ver_831e3d87e767 -H
```

```text
[ESTABLISHED] plan-obs (h_obs_e72da9e5fb15) — exit 0
Summary: plan-obs --from h_ver_831e3d87e767: 1 needed observation(s) on `v_partial`

Candidates (1):
  #0: [needed_observation] v_partial.c1.hidden_buff (cost=2)

Next Actions (1):
  - [record_observation] @v_partial/c1.hidden_buff
    observe missing slot `c1.hidden_buff` (cost 2)
```

レガシーコード全体を読み切る必要はありません。「結論を確定するために、いま確認すべき最小の箇所は `c1.hidden_buff` だけ」と返ってきます。AI エージェントはこの `Next Actions` に従って、必要なファイルだけピンポイントに読みに行きます。

---

## 3. 計算②：仕様の解釈が 2 つに割れたら、一番安い調査順を選ぶ（`plan-obs --adaptive`）

レガシー調査では、「3 年前のバランス調整で `hidden_buff = 30` に下がったはず（安全）」という仮説と、「当時の緊急メンテの切り戻しで `hidden_buff = 90` のまま戻っているのでは？（上限オーバー）」という **2 つの解釈（`interpretation buff_interp`）** が並立することがよくあります。

さらに、調査にもコストの差があります。

- `hidden_buff` を調べるコスト: **2**（定数ファイルを 1 つ見れば分かる）
- `aura_mode` を調べるコスト: **5**（複雑な実行時フラグを追う必要がある）

ここで `archsig plan-obs --adaptive` を実行します。

```sh
archsig plan-obs --interpretation buff_interp \
  --target BuffRules.damage_capped --adaptive -H
```

```text
[REFUTED] plan-obs (h_obs_c205b32f34ec) — exit 1
Summary: interpretation `buff_interp` failed robustness or observation sufficiency

Candidates (4):
  #0: [minimal_observation_set] c1.aura_mode (cost=5)
  #1: [minimal_observation_set] c1.hidden_buff (cost=2)
  #2: [minimal_observation_set] view:BuffRules.read_aura_mode:c1 (cost=5)
  #3: [minimal_observation_set] view:BuffRules.read_hidden_buff:c1 (cost=2)
```

2 つの解釈で安全・違反が割れました（`[REFUTED]`）。どちらの項目を調べても切り分けられるので、ここでは **コスト 2 の `c1.hidden_buff`** から調べます。なお、観測事実と整合する解釈が 0 件になってしまった場合は判定不能（`undetermined`）を返し、誤って「全解釈で安全」と判定することもありません。

---

## 4. 計算③：読めないブラックボックスは、戦闘ログから復元する（`plan-obs --from-trace`）

さらに手強いのが、「複雑すぎてコードを読んでも状態遷移が追えないブラックボックス処理」です。

たとえば、コンボ攻撃を当てたときの内部カウンタ変化を、実際の戦闘ログ（`trace combat_log`）として 4 行だけ記録します。

```text
// 0 ヒット -> 0、1 ヒット -> 1、2 ヒット -> 2、3 ヒット -> 3
trace combat_log on ComboState observing Z by battle_log {
  [] => 0;
  [hit] => 1;
  [hit, hit] => 2;
  [hit, hit, hit] => 3;
}
```

このログへ `archsig plan-obs --from-trace` をかけると、観測済みトレースと整合する **最小次元の状態遷移モデル** を自動で復元します。

```sh
archsig plan-obs --from-trace combat_log \
  --max-state-dim 2 --check-minimality -H
```

```text
[ESTABLISHED] plan-obs (h_obs_b2ac830da338) — exit 0
Summary: plan-obs --from-trace combat_log: established (reconstructed: 1)

Findings (1):
  1. [realization / info] reconstructed operator `hit`
     (LegacyCombatSchema.ComboState -> LegacyCombatSchema.ComboState)

Candidates (1):
  #0: [hankel_sort_realization] LegacyCombatSchema.ComboState (rank 2)
```

出力の `rank 2` は「観測したログと整合する最小モデルを、2 つの内部状態で表せる」ことを示しています。さらに、こうして少しずつ紐解いた構造は、同梱 SKILL の **`archsig-observe`** と **`archsig-visualize`** に渡すだけで、**単一のインタラクティブ HTML 図** としてチームへ共有できます。

- **Layer 1（コード構造）** と **Layer 2+（Law の境界・違反・未観測の霧）** が画面上で双方向に連動し、気になる境界をクリックすると該当する実コードの行範囲へそのまま飛べます。
- 2〜4 ステップの **ガイドツアー**（例：ステップ 1「確定済みの構造」→ ステップ 2「未観測の霧」→ ステップ 3「次に読むべき行番号」）が付くため、新しく入ったメンバーにも 1 分で現在地を伝えられます。
- 外部 CDN 不要の単一 HTML ファイルなので、ローカルでそのまま開いてレビューやオンボーディングに使えます。

---

## 5. こんなこともできる：一括チェックリストより「軽い 1 問」から始める方が安くなる逆転現象

調査項目と仮説が増えてくると、`plan-obs --adaptive` は人間の直感を超える調査順を導き出します。

事前に一括の調査リストを作る **静的監査計画** では、「単独では原因を一意に絞りきれない軽い確認項目（例：コスト `1` の旧シーズン設定フラグ）」は最適リストに 1 つも選ばれず、重い調査をまとめて実行する羽目になります（たとえば総コスト `6`）。

ところが、前の結果を見て次の 1 箇所を決める **適応計画（`--adaptive`）** を計算すると、**静的リストには絶対に入らなかったそのコスト `1` の軽い確認が「最強の初手（決定木の根）」に選ばれ、最悪の総調査コストを `6 → 4`（33% 削減）へ引き下げる** という逆転現象が起きます。

```mermaid
flowchart TD
  S["静的チェックリスト: 一括調査 (総コスト 6)"]
  A["適応計画の初手: 軽い確認 (コスト 1)"] -->|"結果 A"| B["分岐 1: 対象 X のみ確認 (コスト 3 / 計 4)"]
  A -->|"結果 B"| C["分岐 2: 対象 Y のみ確認 (コスト 3 / 計 4)"]
```

「一括チェックリストには載らない軽い確認を最初に聞く」という熟練エンジニアの勘所を、ArchSig はコスト計算から自動で導き出せます。

---

## 6. 適用範囲と限界

- **保証されること**: 未観測を `0` や「安全」と誤認せず、今わかっている範囲から最小の追加観測と適応的な切り分け手順を計算できます。
- **トレース復元の限界**: `--from-trace` が復元するのは「観測した有限トレースと整合する最小の線形状態遷移モデル（`bounded=true`）」です。ログに出ていない未知の条件分岐（例：100 ヒット目だけ別の処理が走る）まで自動的に保証するものではありません。

---

## まとめと次回予告

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-observe` ＋ `archsig-visualize`
- **AI への 1 文**: 「このレガシー処理は全部読まずに、結論が出る最小の 1 箇所だけ `plan-obs` で割り出して、HTML で可視化して」
- **最初に見る出力**: `[UNDETERMINED]` → `plan-obs --from` の最小観測候補と、ガイドツアー付き HTML 図

今日は **仕様書のないレガシーコード** に対して、全部読まずに一歩ずつ切り崩す 3 つの手（`verify` の `undetermined` 判定、`plan-obs --from / --adaptive`、`plan-obs --from-trace` ＋ `archsig-visualize`）を見ました。

これで実践ユースケース編も残すところあと 1 日です。Day 2 の記事で予告した **「TLA+ を手書きしないモデル検査」** の回収回になります。

明日の **Day 11「【UC⑦ 並行処理・状態遷移】TLA+ を手書きしないモデル検査」** では、大型イベント開始直後の高負荷時に **リース期限切れ＋自動リトライ（や 2 端末連打）が噛み合ってゴールドが二重付与されるバグ** を題材に、ArchSig から TLA+（TLC）へ自動でバトンを渡し、結果を還流する双方向連携を実演します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
