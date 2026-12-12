---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "実践ユースケース — ArchSig v0.6.0"
heading: "実践ユースケース集（全 11 シナリオ）"
eyebrow: "DOCS // USE CASES"
description: "ArchSig v0.6.0 の 11 の実践シナリオ：仕様検証、レイヤード構成、修正案最適化、変更影響分析、競合トリアージ、並行 PR 合流、段階移行、TLA+ 連携。"
order: 263
llmsLabel: "ArchSig Docs: Practical Use Cases (JA)"
---

単一コードベースの仕様チェックから、修正案探索・設計比較・リファクタリング、大規模・レガシー対応、複数チーム・並行 PR 統合、TLA+ モデル検査連携まで、**小さな例から大きな例へ** 11 の実践プレイブックを並べています。同梱 SKILL の選び方は [同梱 SKILLs](../../skills/)、診断コードの詳細は [トラブルシューティング](../troubleshooting/) を参照してください。

## やりたいことから逆引きする早見表

| 順 | 現場の課題・やりたいこと | シナリオ | 主コマンド | 推奨 SKILL |
| ---: | --- | --- | --- | --- |
| 1 | 仕様書・業務ルール・設計規約をコードが守っているか確認したい | [シナリオ 1](#シナリオ-1-仕様書や業務ルールを実装コードが守っているか検証する) | `record`, `verify` | `archsig-spec-check` |
| 2 | レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守りたい | [シナリオ 2](#シナリオ-2-レイヤードアーキテクチャの依存方向所有関係ファンアウト上限を守る) | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| 3 | ルール違反を壊さず直す修正案を探し、最小の変更範囲・コストに絞りたい | [シナリオ 3](#シナリオ-3-ルール違反の修正案を探し最小の変更範囲コストに絞る) | `solve`, `solve --optimize`, `explain`, `verify --on` | `archsig-design-explore` |
| 4 | 手元の変更案が通らない理由を突き止め、将来の仕様変更に耐える設計を比べたい | [シナリオ 4](#シナリオ-4-手元の変更案が通らない理由を突き止め将来の仕様変更に耐える設計を比べる) | `solve --why-not`, `solve --diagnose`, `solve --future-req` | `archsig-design-explore` |
| 5 | コード変更後に影響するルールだけ絞り込み、内部リファクタの安全性を確かめたい | [シナリオ 5](#シナリオ-5-コード変更後の影響範囲を絞り込みリファクタリングの安全性を確かめる) | `status`, `lock`, `diff`, `compose --internal-replace` | `archsig-diff-check` |
| 6 | 静的解析・LLM 読解・仕様書の食い違いを優先順位付けして潰したい | [シナリオ 6](#シナリオ-6-静的解析llm-読解仕様書の食い違いを優先順位付けして潰す) | `record --candidate`, `triage`, `diff` | `archsig-spec-check` |
| 7 | 大規模コードを全部読まずに段階検証し、連続操作や局所修正の安全性を確かめたい | [シナリオ 7](#シナリオ-7-コード全体を読まずに段階検証し操作や局所修正の安全性を確かめる) | `verify`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| 8 | 仕様が曖昧なレガシーコードを最小の調査で解明し、整数制約の落とし穴を見抜きたい | [シナリオ 8](#シナリオ-8-仕様が曖昧なレガシーコードを最小の調査で解明し整数制約の落とし穴を見抜く) | `plan-obs`, `solve` | `archsig-observe` |
| 9 | Go・TypeScript・Rust 混在のサービス横断で整合性と ID 同一性を確認したい | [シナリオ 9](#シナリオ-9-多言語マイクロサービス横断で整合性と-id-同一性を確認する) | `verify`, `triage --aliases` | `archsig-observe` |
| 10 | 複数チーム・並行 PR を競合なく合流させ、安全な段階移行計画を組みたい | [シナリオ 10](#シナリオ-10-複数チーム並行-pr-の合流と安全な段階移行を計画する) | `compose`（`--assemble` / `--merge` / `--visibility` / `--migrate`） | `archsig-design-explore` / `archsig-observe` |
| 11 | 並行処理や条件付き状態遷移のデッドロック・競合を TLA+（TLC）で検証したい | [シナリオ 11](#シナリオ-11-並行処理や条件付き状態遷移のデッドロック競合を-tlatlcで検証する) | `tla export`, `tla ingest`, `verify` | `archsig-observe` |

---

## シナリオ 1: 仕様書や業務ルールを実装コードが守っているか検証する

- **こんな場面で**: 割引上限、API 認証条件、金額整合などの業務仕様や設計規約が実装コードで守られているか確認したい。「特定状態のときだけ適用されるルール」で不要な誤検出を出したくない。
- **進め方**:
  1. 対象コードから読み取った事実を `archsig record`（単発または `--batch <FILE|->` の一括投入）で記録します。ソース行範囲と `archsig.lock` は自動で紐づきます。
     ```sh
     archsig record --map maps/billing.archmap --snapshot v1 \
       --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
       --subject inv_ok:Invoice --set subtotal=1000 --set discount=200 --set total=800
     ```
  2. `archsig verify --snapshot v1 -H` を実行します。ルールに適合していれば `established`（exit `0`）、`when` 前提に当てはまらない対象は `not_applicable` として区別されます。
  3. 上限超過などの変更を差分スナップショット `v2` に記録して `archsig verify --snapshot v2` を実行すると、`refuted`（exit `1`）とともに違反箇所の 1-based 実ファイル行範囲（`findings[].locations`）が返ります。

## シナリオ 2: レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守る

- **こんな場面で**: `Api -> App -> Domain -> Infra` のような層構造で、「`Domain` から `Infra` への直接依存を禁止する」「各モジュールのファンアウト上限を守る」「必須タグを持つ」といった構造ルールを継続的に検査し、上限超過時の最小修正案も求めたい。
- **進め方**:
  1. **構造と層ルールを宣言する**: `*.atoms` で層（`data Layer`）、所有関係（`Owned<Module, self>`）、逆参照（`Ref<System>`）、有向依存辺（`arrow Dependency`）、集合・マップ（`Set<Text>` / `Map<Layer, Z>`）を定義し、`*.law` で `match`・`forall`・`exists` を用いて層順序と上限ルールを記述します。
  2. **正常構成を確認する**: `archsig verify --snapshot v1` で `established`（exit `0`）を確認します。
  3. **禁止依存を検出する**: `Domain -> Infra` の依存が入った `v2_bad_edge` に `archsig verify --snapshot v2_bad_edge` を実行すると、`refuted`（exit `1`）で `LayerRules.layered_integrity` の違反と 1-based の該当ソース行範囲を報告します。
  4. **上限超過の修復案を求める**: `v3_limit_over` に `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` を実行すると、`layer` と `host` を固定したまま `Module.limit` を調整する候補解（exit `0`）を算出します。

## シナリオ 3: ルール違反の修正案を探し、最小の変更範囲・コストに絞る

- **こんな場面で**: 仕様違反が見つかったが、触ってよい設定やフィールドは限られている。既存のルールを壊さずに直せる具体的な修正案をいくつか比較し、変更箇所やコストが最小の案を選んでからコードへ反映したい。
- **進め方**:
  1. **修正候補を探索する**: `archsig solve --change Rules.fix_pair --snapshot v0` を実行すると、制約を満たす修正案がインデックス付きハンドル `h_...#0, #1, ...` として返ります（`Bool`/有限 `data` と `Z`/`Q`/`Fp` の混在パラメータや非線形制約にも対応）。
  2. **根拠を確認し、適用前に元ルール上で再検証する**: `archsig show h#0` で割当値を確認し、`archsig explain h -H` で根拠・適用範囲を確認したうえで、`archsig verify --on h#0` を実行して全ルールが通ることを事前に確かめます。
  3. **変更範囲とコストを最小化する**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` を実行すると、触る箇所が最小の案やコストとのトレードオフ（パレート最適案）を並べて比較できます。

## シナリオ 4: 手元の変更案が通らない理由を突き止め、将来の仕様変更に耐える設計を比べる

- **こんな場面で**: 自分が考えた修正案がルールに弾かれたが、どの制約に引っかかっているのかはっきり知りたい。また、今の制約ではそもそも直せないのか、将来の新税率などの仕様変更に対して現行設計と代替設計のどちらが耐えられるかをコードを書く前に判断したい。
- **進め方**:
  1. **手元の具体案が却下される理由を一括確認する**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` を実行すると、`fix`・`allow`・`goal`・`invariant` のどれに違反しているかを途中で止めずにすべて報告します（未観測を仮定したい場合は `=missing` も指定可能）。
  2. **そもそも解が存在しない原因と設計の脆さを診断する**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` を実行すると、「解なし」の検算証拠と矛盾し合う最小ルール群を特定します。共通解がある場合でも、複数ルールが冗長・脆く重なっていれば警告を出します。
  3. **将来の要求変更に対する耐性を設計案どうしで比べる**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` で現行設計（`Rules`）と代替設計（`AltRules`）の耐性を比較します。

## シナリオ 5: コード変更後の影響範囲を絞り込み、リファクタリングの安全性を確かめる

- **こんな場面で**: 機能追加やリファクタリングでソースコードが変わった。古くなった観測と影響を受けるルールだけを素早く特定し、公開インターフェースを変えずに内部実装を差し替えても安全か確認したい。
- **進め方**:
  1. **陳腐化を検出する**: `archsig status --freshness` を実行すると、純粋な行移動（`line_shifted`）と内容変更（`stale_content`）を区別して報告します（exit `1`）。通常の `archsig lock` は既存アンカーを無断上書きしません。
  2. **行移動だけを安全に追従する**: `archsig lock --relocate` で内容が変わっていない行移動だけを `.archmap` と `archsig.lock` の双方へ原子的に追従します。
  3. **影響するルールを絞り、修正前後を比較する**: `archsig diff --impact` で変更ファイルから影響を受ける設計ルール宣言だけを抽出します。修正後のスナップショットを記録したら `archsig diff v0 v1 [--snf-reuse]` で解消（`invariant_fixed`）や退行（`invariant_regression`）を確認します。
  4. **公開 API を固定した内部差し替えを検証する**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` で、外部から見える振る舞いを保ったまま内部実装を置き換えられるか確認します。

## シナリオ 6: 静的解析・LLM 読解・仕様書の食い違いを優先順位付けして潰す

- **こんな場面で**: コンパイラや Linter の出力、AI のコード読解結果、仕様書の記述が食い違っている。人間が確認すべき優先度の高い箇所から効率よく片付けたい。
- **進め方**:
  1. 確定前の読解結果や食い違う値を `--candidate` として記録します（`via static_analysis` と `via llm_candidate` を明確に分離）。
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. `archsig triage --snapshot v1` を実行すると、矛盾を引き起こしている極小衝突集合（MUS）と、人間が確認すべき優先順位（未確定の LLM 読解候補 `high_llm_candidate` を最優先、1-based 実コード行範囲付き）が返ります。
  3. 該当行を人間が確認して `record --remove candidate` または `record --snapshot v2 --extends v1` で確定値を記録し、`archsig diff v1 v2` で競合解消を確認します。

## シナリオ 7: コード全体を読まずに段階検証し、操作や局所修正の安全性を確かめる

- **こんな場面で**: 大規模リポジトリを最初から全部読む時間がない。分かっている事実だけで今すぐ判定できる部分を出し、「次にどこを読めば結論が確定するか」だけ知りたい。また、連続操作や公開 API 固定下での局所修正可否も確認したい。
- **進め方**:
  1. **不足箇所を特定して必要な所だけ読む**: 未観測値（`missing`）がある状態で `archsig verify --snapshot v_miss` を実行すると、`undetermined`（exit `2`）と `missing_slots[]` を返します。続けて `archsig plan-obs --from <handle>` で次に確認すべき最小の箇所を算出します。
  2. **未確認候補の矛盾を絞り込む**: 複数の未確認候補が食い違っている場合は、矛盾の原因になっている最小の候補セット（MUS）を自動で絞り込みます。
  3. **連続操作しても壊れないか確認する**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` で、操作を任意の回数繰り返してもルールが保たれるか（壊れる場合は最短の失敗手順と安全領域）を計算します（無ガード遷移および `Bool`/有限 `data`/`Option`/タプル条件付き遷移に対応）。
  4. **公開 API を固定したまま局所だけで直せるか判定する**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` で、外部境界を変えずに局所変更だけで修復可能か（不可能な場合は根拠と実コード位置）を確認します。

## シナリオ 8: 仕様が曖昧なレガシーコードを最小の調査で解明し、整数制約の落とし穴を見抜く

- **こんな場面で**: 仕様書が古く複数解釈が並立するレガシーコードやブラックボックス処理を最小の確認コストで解明したい。また、金額・個数など「整数でしか設定できない値」のせいで修正が不可能なケースを事前に見抜きたい。
- **進め方**:
  1. **複数解釈を切り分ける最小の確認計画を立てる**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` で確認コスト順の観測計画と適応的決定木を生成します。整合する解釈が 0 件なら「空ファイバー」として `undetermined` を返し、誤って「全解釈で成立」と判定しません。
  2. **入出力ログからブラックボックスの最小モデルを復元する**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` で観測済みトレースと整合する最小の状態遷移モデルを復元します（`--compare` で既存ルールとの違いを生む最短入力列も検出）。
  3. **「分数なら解けるが整数では解けない」落とし穴を検知する**: `Z`（整数）型フィールドに対する `archsig solve --change CellZR.fix_z --target CellZR.odd_z`（例: `2 * z == 1`）では、有理数解で誤魔化さず「整数解なし（`refuted`）」と検算証拠を返します。

## シナリオ 9: 多言語・マイクロサービス横断で整合性と ID 同一性を確認する

- **こんな場面で**: Go・TypeScript・Rust など複数言語のサービスが連携しており、言語別 Linter ではサービス間の設計整合を検証できない。また、別サービスにある 2 つの ID を同じものとして統合してよいかも判断したい。
- **進め方**:
  1. **言語に依存せず共通ルールで検証する**: `.go`・`.ts`・`.rs` の実ファイル行アンカーを共通スキーマ（`.atoms`）へ記録して `archsig verify` を実行すると、実装言語の違いによらず同一の設計ルールで一貫判定できます。
  2. **別名・ID 統合の妥当性を確かめる**: `candidate alias u1 == b1` を記録したうえで `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias` を実行します。`when` ガードや外部から見える振る舞いが食い違う場合は統合を拒否（`refuted`）し、分離反例と正規化診断を報告します。

## シナリオ 10: 複数チーム・並行 PR の合流と、安全な段階移行を計画する

- **こんな場面で**: 複数チームが担当領域ごとにモデルを持っている、複数の PR が並行して進んでいる、あるいは旧仕様から新仕様へ無停止で段階移行したい。
- **進め方**:
  1. **チーム別の観測モデルを統合する**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` で担当別スナップショットを 1 つのモデルに統合します。
  2. **並行 PR が競合せず合流できるか確認する**: `archsig compose --merge <h1#0> <h2#0>` で複数の修正ハンドルが互いに壊し合わずに合流できるか検証します（3 本以上の PR や可逆プロトコルの往復整合にも対応）。
  3. **公開インターフェースの不足を見つける**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` で、現在の公開情報だけでは判定できない抜け（偽一致反例）と最小限追加公開すべき項目を求めます。
  4. **安全な段階移行ルートを計画する**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` で同時変更幅やステップ上限を守りながら移行経路を探索し、有限ステップだけ見て見落としやすい全体整合の障害も検出します。
  5. **粗い仕様と細かい実装の解像度差を検査する**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` で、抽象化や剰余計算による条件ガードのすり抜けや振る舞いの食い違いを検査します。

## シナリオ 11: 並行処理や条件付き状態遷移のデッドロック・競合を TLA+（TLC）で検証する

- **こんな場面で**: 複数ワーカーの競合や数値条件付きの遷移など、インターリービングによるデッドロックや不変条件違反をモデル検査で潰したいが、TLA+ 仕様を手書きして二重管理するのは避けたい。
- **進め方**:
  1. **モデル検査が必要な境界を自動検知する**: 数値比較を含む `when` ガード付き `operation`（例: `d >= 1`）に `archsig verify --all-words` を実行すると、`guarded_operation_requires_model_check`（exit `2`）と `tla export` の案内が返ります。
  2. **TLA+ 仕様を自動導出する**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` で `.tla`・`.cfg`（既定でデッドロック検査有効）・`tla-mapping.json` を生成します。
  3. **TLC の結果を ArchSig へ還流する**: TLC 実行後、`archsig tla ingest` で反例トレース（`refuted`）または有限境界内の通過結果（`established`、`proof_scope.bounded = true`）を `.archmap` に取り込みます。詳細は [TLA+ 双方向連携](../tla/) を参照してください。
