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
  3. 分岐②（既存設計では詰む）：企画の Excel（有理数 Q）では通る 3 人レイド報酬分配が、整数ゴールド（Z）では mod 9 障害で破綻することを実装前に見抜き（solve --diagnose --rational-relax）、Day 5 の設計フェーズへ戻る判断。
  4. 後半「こんなこともできる」：公開 API の内側に完全に閉じた複雑な旧モジュールは「今は触らなくてよい」と判定でき、逆に 100% 削除した限定イベントが残す内部配線の偏り（見えない後遺症）とリファクタリングの損益分岐点も計算できること。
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

> **開発ストーリーの現在地（Stage 4／Season 2 大型アップデート）**
> Day 5〜7 で育ててきたオンライン RPG の報酬＆経済基盤（QuestVault）に **Season 2 の大型アップデート** が来た場面で、**2 つの分岐（維持できる → テストへ ／ 維持できない → Day 5 の設計へ）** を ArchSig で判定します。

```mermaid
flowchart LR
  Req["Season 2 の変更依頼"] --> Check["ArchSig で事前判定"]
  Check -->|"internal-replace 合格"| Keep["分岐①: 既存設計を維持（内部刷新 → Day 7 のテストへ）"]
  Check -->|"diagnose 整数不可解"| Redesign["分岐②: 既存設計では詰む（Day 5 の設計フェーズへ戻る）"]
```

---

## 1. 準備：コードが変わってもモデルは腐らない（鮮度管理と影響抽出）

仕様変更の前に、まず実コードへコメントや小さな編集が入ったとします。従来の形式手法では「コードが 2 行ずれただけでモデルとの対応が壊れる」のが悩みでした。

ArchSig はソースコードを唯一の基準（SSOT）とし、`archsig.lock` で行範囲と抜粋ハッシュを管理します。同梱 SKILL の `archsig-diff-check` が行う流れはシンプルです。

1. `archsig status --freshness` で **「行位置だけずれた箇所（`line_shifted`）」** と **「中身が書き換わった箇所（`stale_content`）」** を区別して検出する。
2. 単なる行ズレなら `archsig lock --relocate` で安全に自動追従する（中身が変わった箇所は無断上書きせず安全停止し、確認後に `--rehash --anchor` で個別承認する）。
3. `archsig diff --impact --changed <file>` で、今回の変更が影響する Law 宣言だけを抽出する。

実際に `src/post_storage.ts` の先頭へコメントを 2 行足して実行すると、行ズレだけを安全に追従してくれます。

```text
$ archsig status --freshness -H
[REFUTED] status — exit 1
Findings (2):
  1. [violation / blocking] anchor `src/post_storage.ts:2-4` shifted to 4-6 (line_shifted)

$ archsig lock --relocate -H
[ESTABLISHED] lock — exit 0
Summary: relocated 1 anchor(s), skipped 0
```

これで「全ルールを最初からやり直す」ことなく、影響する範囲だけに集中できます。なお、「コメントを足すたびに手動で `lock --relocate` を叩くのは面倒では？」と思うかもしれませんが、普段は PR 作成時に **AI エージェント（`archsig-diff-check`）が裏側で自動追従まで回し、中身が書き換わった箇所だけ人間へ確認を上げる** 運用になります。

また、ArchSig は外部ランタイム不要の単一バイナリで動作し、今回の内部差し替え検証や差分チェックも手元で **数十ミリ秒（40〜55 ms 程度）** で完結します。変更していない部分の計算結果はキャッシュから再利用され、`--no-cache` でゼロから計算したときと 1 バイトも変わらない結果が返ります。

---

## 2. 分岐① 既存設計を維持できる：内部データ構造の安全な差し替え

シーズン 2 最初の依頼は **リファクタリング** です。

報酬ポストのレコード肥大化を抑えるため、**アプリ審査やクライアント更新を一切挟まず無停止で**、内部保存形式だけを旧来のフラットな累計カウンタ（`legacy_counter`）から 2 単位のバンドル保存（`bundle_slots`）へ刷新します。公開 API の項目は有理数 `Q` 換算（または 2 刻み）を前提とし、**クライアントへ公開している API（`claimed_gold` と `remaining_quota`）から見える関係は 1 ミリも変えたくありません**。

旧構造と新構造のルールを並べ、公開境界（`expose client_api`）を固定します。

```text
// 旧構造（LegacyPostLayout）: 累計カウンタと残り枠の合計が常に 1000
law LegacyPostLayout using Day78Schema {
  expose client_api(p: PostStorage) {
    reads p.claimed_gold, p.remaining_quota;
  }
  invariant required quota_conservation(p: PostStorage) {
    p.claimed_gold - p.legacy_counter == 0
    and p.legacy_counter + p.remaining_quota == 1000
  }
}

// 新構造（SlotPostLayoutValid）: 2 刻みのスロット数で表現しても総枠 1000 を保存
law SlotPostLayoutValid using Day78Schema {
  expose client_api(p: PostStorage) {
    reads p.claimed_gold, p.remaining_quota;
  }
  invariant required quota_conservation(p: PostStorage) {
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
  --snapshot v_post -H
```

```text
[REFUTED] compose (h_cmp_36f8696422c6) — exit 1
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutBroken`: refuted
```

次に、総枠 `1000` を正しく保つ `SlotPostLayoutValid` で実行します。

```sh
archsig compose --internal-replace \
  --expose LegacyPostLayout.client_api \
  --before-law LegacyPostLayout --after-law SlotPostLayoutValid \
  --snapshot v_post -H
```

```text
[ESTABLISHED] compose (h_cmp_db6e9a03b549) — exit 0
Summary: internal-replace `LegacyPostLayout` -> `SlotPostLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyPostLayout` and `SlotPostLayoutValid`
```

公開 API から見える関係が一致すると判定されました。さらに **`archsig verify --closed-scope`** を使えば「公開 API を一切いじらず、局所変更の範囲だけで今後の違反も直せるか」まで事前に確認できます。これで **「既存設計を維持したまま、内部書き換えと Day 7 のテストフェーズへ進んでよい」**（全体図の緑の戻り矢印）と胸を張って判断できます。

---

## 3. 分岐② 既存設計では維持できない：企画の Excel は通るのに整数実装で詰む

続いて 2 つ目の依頼は **新しい仕様変更** です。

企画から「シーズン 2 の 3 人パーティ・レイドでは、報酬プール `100 G` を **端数受け皿なし・1 ゴールド単位の整数（`Z`）で厳密に均等割り** したい（`3 * r.share == r.pool`）」という新しいルール（`RaidSplitRules`）が追加されました。端数 `1 G` を切り捨てると「報酬が足りない」と CS 炎上につながり、切り上げると毎回 `1 G` ずつ無限増殖してしまうため、`Math.round` で誤魔化すわけにはいきません。

企画書の Excel や浮動小数点の試算（有理数 `Q`）では `33.33... G` として辻褄が合って見えます。ところが、`archsig solve --diagnose --rational-relax` を走らせるとどうなるでしょうか。

```sh
archsig solve --change RaidSplitRules.adjust_share \
  --target RaidSplitRules.equal_three_split \
  --snapshot v_raid --diagnose --rational-relax -H
```

```text
[REFUTED] solve (h_sol_48c55096efcb) — exit 1
Summary: RaidSplitRules.adjust_share: no integer repair exists under Z SNF exact arithmetic

Findings (3):
  1. [realization / info] 有理緩和参考解（Z 判定とは厳密分離）: ds=1/3 (rational_relaxation_comparison)
  3. [obstruction / blocking] 有理可解・整数不可解障害
     （mod 3^2 = 9 で局所非可解、SNF合意=true） (integer_prime_power_unsolvable)

Next Actions (1):
  - [ask_human: review_constraints_or_scope] options=[expand_allow, review_invariant]
    no repair satisfies constraints within current allow scope
```

ArchSig は「有理数（小数）なら `ds = 1/3`（`33 + 1/3 G`）で解ける」という参考情報と、**「しかし整数ゴールド（`Z`）の厳密判定では `mod 9` の整数制約により絶対に解が存在しない」** という判定を厳密に分離して返します。

実際、この種の「内部は高精度小数・最終決済は整数単位」の丸めズレは、実在の OSS（EC 基盤の決済・返金処理など）でも本番例外を引き起こす定番の罠です。コードを書いてから `Math.round` で誤魔化す必要はありません。ここで **「既存設計では維持できない → Day 5 の設計フェーズへ戻り、端数を受け止めるギルド端数プールを設計に追加する」**（全体図のオレンジの戻り矢印）と即決できます。

---

## 4. こんなこともできる：「今は触らなくてよい旧コード」の判定と、削除済みイベントが残す見えない後遺症

リファクタリングの現場では、さらに 2 つの難しい判断を ArchSig の計算で裏付けられます。

### ① 「複雑でも今は触らなくてよい箇所」と「小さくても危険な箇所」を見分ける

見た目が複雑で分岐の多い旧アイテム集計モジュールでも、`compose --internal-replace` と `diff --impact` で **公開 API の境界の内側に完全に閉じている** ことが確認できれば、他チームの変更コストを増やす波及はありません。リファクタリング投資を回収できる見込みが薄いため、**「今は触らない」** と根拠を持って判断できます。逆に、わずか 15 行の綺麗なコードでも内部表現を公開 API の外へ漏らしていれば、最優先でリファクタリングすべき箇所として浮かび上がります。

### ② 100% 削除した期間限定イベントが残す「内部配線の偏り（見えない後遺症）」

期間限定イベント（標準ルートを一時凍結）を実施中に恒久機能を最小コストで実装し、その後 **イベントのコードを 100% 削除した** とします。今日の `verify` は 100% 緑になります。しかし、イベント当時の迂回ルートへ偏った内部配線が残ったままだと、次のシーズン機能追加で突然「局所変更だけでは対応できない」「修復コストが 5 倍に跳ね上がる」といった問題を引き起こします。

ArchSig の `solve` と `--future-req` を使えば、「偏りを抱えたまま場当たり対応する案」と「今だけ少し多めに投資して内部配線を整え直す案（あと何回分の機能追加で元が取れるかの損益分岐点）」を比較し、リファクタリングのタイミングまで定量判断できます。

---

## 5. コア 4 日間のまとめと、明日からの応用 3 日間

### 自分の現場で 1 分で試す（同梱 SKILL プロンプト）

- **使う SKILL**: `archsig-diff-check`
- **AI への 1 文**: 「このリファクタ案が公開 API を壊さないか、また新仕様に整数制約の詰まりがないか `archsig-diff-check` で確かめて」
- **最初に見る出力**: `compose --internal-replace` の合否と、`--rational-relax` の有理・整数ギャップ

これで、**「1 枚の統一 Law で貫く開発サイクル」** が 1 周しました。

- **Day 5（設計）**: コードを書く前に Law を書き、設計案の探索と将来の変更耐性を比べる。
- **Day 6（実装・検証・修復）**: 同じ Law で複数ファイルにまたがる実装の違反と読解の食い違いを突き止め、最小変更で直す。
- **Day 7（テスト設計・最適化）**: 同じ Law の上で、バグを見逃さずにテストを束ねる入力を設計する。
- **Day 8（仕様変更・リファクタ）**: 同じ Law を軸に、「内部差し替えで済むか／設計へ戻るか」を計算で分岐する。

明日からの **応用 3 日間（Day 9〜11）** では、この開発サイクルをさらに過酷な現場へ広げます。

まずは明日の **Day 9「【UC⑤ チーム / 多言語】『単体では通るのにマージすると壊れる』を防ぐ」**。Go・TypeScript・Rust の 3 チームが並行して PR を出す現場で、単体では緑の PR 同士がマージした瞬間に破綻する事故を合流前に止め、さらに「2 本ずつなら全部緑なのに 3 本揃うと壊れる」3 者衝突や、フィーチャーフラグ OFF 先行 PR に潜む未起動配線の検出まで紹介します。

---

- **リポジトリトップページ**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 リリース**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
