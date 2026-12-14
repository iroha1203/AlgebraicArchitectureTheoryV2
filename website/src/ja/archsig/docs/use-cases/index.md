---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "実践ユースケース — ArchSig v0.6.0"
heading: "実践ユースケース集（全 12 シナリオ）"
eyebrow: "DOCS // USE CASES"
description: "ArchSig v0.6.0 の 12 の実践シナリオ：設計探索、テスト条件の選択・最適化、仕様検証、修復、変更影響分析、並行 PR 合流、段階移行、TLA+ 連携。"
order: 263
llmsLabel: "ArchSig Docs: Practical Use Cases (JA)"
---

> **このページでわかること**: 設計探索・テスト設計・実装検証・修復・仕様変更まで、共通の Law 群から必要な Law を選んで回せる 12 の実践シナリオを「小さな例から大きな例へ」順に紹介しています。どの場面でどのコマンドを打てばよいかがすぐ見つかります。

下の早見表から、今の課題に近いシナリオを選んでください。AI エージェント向け SKILL の選び方は [同梱 SKILLs](../../skills/)、診断コードの詳細は [トラブルシューティング](../troubleshooting/) にあります。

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
| 12 | 故障を見分けるテスト入力・観測タイミングを設計し、重複テストを安全に削減・合成したい | [シナリオ 12](#シナリオ-12-故障を見分けるテスト条件を設計し重複テストを安全に削減合成する) | `diff --impact`, `plan-obs --check-fibers`, `solve` | `archsig-diff-check` / `archsig-observe` |

---

## シナリオ 1: 仕様書や業務ルールを実装コードが守っているか検証する

- **こんな場面で**: 割引上限、API 認証条件、金額整合などの業務ルールを、実コードから観測した事実が守っているか確かめたい。「特定の状態のときだけ適用されるルール」で誤検出を出したくない。
- **進め方**:
  1. 静的解析・AI エージェント・人間がコードから読み取った事実を `archsig record`（1 件ずつ、または `--batch <FILE|->` で一括投入）で `.archmap` に記録します。行番号アンカーと `archsig.lock` は自動で管理されます。
     ```sh
     archsig record --map maps/billing.archmap --snapshot v1 \
       --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
       --subject inv_ok:Invoice --set subtotal=1000 --set discount=200 --set total=800
     ```
  2. `archsig verify --snapshot v1 -H` を実行します。ルールを満たしていれば `established`（exit `0`）、`when` 条件に当てはまらない対象は `not_applicable` と区別されます。
  3. 上限超過の変更を `v2` に記録して `archsig verify --snapshot v2` を実行すると、`refuted`（exit `1`）と 1-based の該当行範囲（`findings[].locations`）が返ります。

## シナリオ 2: レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守る

- **こんな場面で**: `Api -> App -> Domain -> Infra` のような層構成で、「`Domain` から `Infra` への直接依存を禁止する」「モジュールごとの依存先上限を守る」「必須タグを持たせる」といった構造ルールをチェックし、上限超過時の最小修正案も出したい。
- **進め方**:
  1. **構造とルールを定義し、観測を記録する**: `*.atoms` で層（`data Layer`）、所有関係（`Owned<Module, self>`）、逆参照（`Ref<System>`）、有向辺（`arrow Dependency`）、集合・マップ（`Set<Text>` / `Map<Layer, Z>`）を定義し、`*.law` で `match`・`forall`・`exists` を使って層順序と上限ルールを書き、観測したモジュールと依存辺を `*.archmap` に記録します。
  2. **正常な状態を確認する**: `archsig verify --snapshot v1` で `established`（exit `0`）を確認します。
  3. **禁止された依存を見つける**: `Domain -> Infra` が入った `v2_bad_edge` に `archsig verify --snapshot v2_bad_edge` を実行すると、`refuted`（exit `1`）で `LayerRules.layered_integrity` の違反と 1-based の該当行範囲が出ます。
  4. **最小の上限調整案を出す**: `v3_limit_over` に `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` を実行すると、`layer` と `host` を固定したまま `Module.limit` を直す候補（exit `0`）を計算します。

## シナリオ 3: ルール違反の修正案を探し、最小の変更範囲・コストに絞る

- **こんな場面で**: ルール違反が見つかったが、触ってよい設定や項目は限られている。既存のルールを壊さない修正案をいくつか比べ、変更範囲やコストが最小の案を選んでからコードを直したい。
- **進め方**:
  1. **修正候補を出す**: `archsig solve --change Rules.fix_pair --snapshot v0` で、全ルールを満たす修正案を番号つきハンドル `h_...#0, #1, ...` として取得します（`Bool`/有限 `data` と `Z`/`Q`/`Fp` の混在や非線形制約にも対応）。
  2. **中身を確認して再検証する**: `archsig show h#0` で変更値を見て、`archsig explain h -H` で根拠を確認し、`archsig verify --on h#0` で元ルールがすべて通ることを事前に確かめます。
  3. **変更範囲とコストを最小化する**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` で、触る箇所が最小の案やコストとのバランス（パレート最適案）を並べます。

## シナリオ 4: 手元の変更案が通らない理由を突き止め、将来の仕様変更に耐える設計を比べる

- **こんな場面で**: 自分が考えた修正案が弾かれた理由を漏れなく知りたい。また、そもそも今の制約で直せるのか、将来の仕様変更（新税率など）に強いのは現行設計と代替設計のどちらか、実装前に判断したい。
- **進め方**:
  1. **却下理由をすべて表示する**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` を実行すると、`fix`・`allow`・`goal`・`invariant` のどれに反しているかを途中で止めずにすべて返します（未観測を仮定したいときは `=missing` も指定可）。
  2. **解がない原因と設計の脆さを調べる**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` で「解なし」の証拠と矛盾する最小ルール群を特定します。解がある場合でも、ルールどうしが冗長・脆く重なっていれば警告が出ます。
  3. **将来の要求変更への強さを比べる**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` で、現行設計（`Rules`）と代替設計（`AltRules`）の耐性を比べます。

## シナリオ 5: コード変更後の影響範囲を絞り込み、リファクタリングの安全性を確かめる

- **こんな場面で**: 機能追加やリファクタリングでコードが変わった。古くなった観測や影響するルールだけを素早く洗い出し、公開 API を変えない内部差し替えが安全かどうかも確かめたい。
- **進め方**:
  1. **ズレを検知する**: `archsig status --freshness` を実行すると、単なる行移動（`line_shifted`）と中身の変化（`stale_content`）を区別して報告します（exit `1`）。通常の `archsig lock` はズレたアンカーを勝手に上書きしません。
  2. **行移動だけを自動で追従する**: `archsig lock --relocate` で、中身が変わっていない行移動だけを `.archmap` と `archsig.lock` にまとめて反映します。
  3. **影響ルールを絞り、前後を比較する**: `archsig diff --impact` で変更ファイルに関係するルールだけを抽出します。新スナップショットを記録したら `archsig diff v0 v1 [--snf-reuse]` で修正された項目（`invariant_fixed`）と退行（`invariant_regression`）を確認します。
  4. **公開 API を固定した内部差し替えを検証する**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` で、外部から見える保証を保ったまま内部実装を置き換えられるか確認します。

## シナリオ 6: 静的解析・LLM 読解・仕様書の食い違いを優先順位付けして潰す

- **こんな場面で**: コンパイラや Linter の出力、AI のコード読解、仕様書の内容が食い違っている。人間が確認すべき優先度の高い箇所から順に片付けたい。
- **進め方**:
  1. 未確認の読解結果や食い違う値を `--candidate` で記録し、`static_analysis` と `llm_candidate` を明確に分けます。
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. `archsig triage --snapshot v1` を実行すると、矛盾を引き起こしている最小の組（MUS）と、人間が確認すべき優先順位（未確定の LLM 候補 `high_llm_candidate` を最優先、1-based 行範囲つき）が返ります。
  3. 指摘された行を確認し、`record --remove candidate` または `record --snapshot v2 --extends v1` で確定値を記録して、`archsig diff v1 v2` で解消を確かめます。

## シナリオ 7: コード全体を読まずに段階検証し、操作や局所修正の安全性を確かめる

- **こんな場面で**: リポジトリが大きすぎて最初から全部は観測できない。今記録してある事実だけで判定を出し、「次にどこを観測すれば結論が出るか」だけ知りたい。連続操作や公開 API を固定した局所修正の可否も確かめたい。
- **進め方**:
  1. **不足箇所だけ特定して観測する**: 未観測値（`missing`）がある状態で `archsig verify --snapshot v_miss` を実行すると、`undetermined`（exit `2`）と `missing_slots[]` が返ります。続けて `archsig plan-obs --from <handle>` で次に観測すべき最小箇所を出します。
  2. **候補どうしの矛盾を絞り込む**: 未確認候補が食い違っているときは、原因の最小セット（MUS）を自動で抽出します。
  3. **操作を繰り返しても壊れないか確認する**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` で、操作を何度繰り返してもルールが保たれるか（壊れる場合は最短の失敗手順と安全領域）を計算します（無ガード遷移および `Bool`/有限 `data`/`Option`/タプル条件付き遷移に対応）。
  4. **公開 API を変えずに局所だけで直せるか判定する**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` で、外部境界を変えずに直せるか（直せない場合は根拠とソース位置）を確かめます。

## シナリオ 8: 仕様が曖昧なレガシーコードを最小の調査で解明し、整数制約の落とし穴を見抜く

- **こんな場面で**: 古い仕様書しかなく複数の解釈が成り立つレガシーコードや、入出力ログしかないブラックボックスを最小の手間で解明したい。また、金額や個数など「整数しか取れない項目」のせいで修正できないケースを事前に見抜きたい。
- **進め方**:
  1. **複数解釈を切り分ける最小の調査計画を作る**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` で確認コスト順の計画と適応的決定木を作ります。合う解釈が 0 件なら空ファイバーとして `undetermined` を返し、誤って合格にしません。
  2. **入出力ログから最小モデルを復元する**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` で、記録されたトレースと一致する最小の状態遷移モデルを復元します（`--compare` で既存ルールと差が出る最短入力列も検出）。
  3. **「分数なら解けるが整数では解けない」を見抜く**: `Z`（整数）型フィールドに対する `archsig solve --change CellZR.fix_z --target CellZR.odd_z`（例: `2 * z == 1`）では、分数解で誤魔化さず `refuted` と検算証拠を返します。

## シナリオ 9: 多言語・マイクロサービス横断で整合性と ID 同一性を確認する

- **こんな場面で**: Go・TypeScript・Rust などが混在するサービス群で、言語別 Linter では見られないサービス横断のルールを検証したい。別サービスにある 2 つの ID を同じものとして統合してよいかも判定したい。
- **進め方**:
  1. **言語の違いを超えて 1 つのルールで検証する**: `.go`・`.ts`・`.rs` から読み取った事実を行アンカー付きで共通スキーマ（`.atoms`）の `.archmap` に記録して `archsig verify` を実行すれば、どの言語で書かれていても同じルールで判定できます。
  2. **ID 別名の統合可否を調べる**: `candidate alias u1 == b1` を記録して `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias` を実行します。`when` ガードや外から見える振る舞いが食い違う場合は統合を拒否（`refuted`）し、分離反例と正規化診断を返します。

## シナリオ 10: 複数チーム・並行 PR の合流と、安全な段階移行を計画する

- **こんな場面で**: 複数チームが別々のサブシステムを担当している、複数の PR が並行している、あるいは旧仕様から新仕様へ無停止で段階移行したい。
- **進め方**:
  1. **チーム別のモデルを結合する**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` で担当別スナップショットを 1 つのモデルにまとめます。
  2. **並行 PR が衝突せず合流できるか確認する**: `archsig compose --merge <h1#0> <h2#0>` で、独立した修正ハンドルどうしがルールを壊さず合流できるか検証します（3 本以上の PR や可逆プロトコルの往復整合にも対応）。
  3. **公開 API に足りない項目を見つける**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` で、今の公開情報だけでは見抜けない抜け（偽一致反例）と、最小限追加公開すべき項目を計算します。
  4. **安全な段階移行ルートを探す**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` で同時変更数やステップ上限を守った移行経路を探し、有限ステップだけ見ていると見逃しやすい全体整合の障害も検出します。
  5. **粗い仕様と細かい実装のズレを検査する**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` で、抽象化や剰余計算によって条件ガードのすり抜けや振る舞いの食い違いが起きないか調べます。

## シナリオ 11: 並行処理や条件付き状態遷移のデッドロック・競合を TLA+（TLC）で検証する

- **こんな場面で**: 複数ワーカーの競合や数値条件つきの状態遷移で起きるデッドロック・不変条件違反をモデル検査で潰したいが、TLA+ 仕様を手書きで二重管理したくない。
- **進め方**:
  1. **モデル検査が必要な箇所を自動で見つける**: 数値比較を含む `when` ガード付き `operation`（例: `d >= 1`）に `archsig verify --all-words` を実行すると、`guarded_operation_requires_model_check`（exit `2`）とともに `tla export` の案内が返ります。
  2. **TLA+ 仕様を自動生成する**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` で `.tla`・`.cfg`（既定でデッドロック検査有効）・`tla-mapping.json` を出力します。
  3. **TLC の結果を ArchSig に取り込む**: TLC を実行したあと `archsig tla ingest` で反例トレース（`refuted`）または有限範囲での通過結果（`established`、`proof_scope.bounded = true`）を `.archmap` に戻します。詳しくは [TLA+ 双方向連携](../tla/) をご覧ください。

## シナリオ 12: 故障を見分けるテスト条件を設計し、重複テストを安全に削減・合成する

- **こんな場面で**: 設計に使った Law をそのままテスト設計にも活かしたい。あるいは、大量のテストが CI を圧迫しているが「どのテストを削ったりまとめたりしても、想定する故障の見分けを失わないか」を数学的に検算したい。
- **進め方**:
  1. **影響テストを絞り込む（選択）**: `archsig diff --impact` で変更の影響を受ける Law を特定し、対応するテストだけを選び出します。
  2. **削減で区別が潰れないか検算する（削減）**: `archsig plan-obs --check-fibers` で、残す観測値が同じなのに検出したい違反の有無が分かれる実装対（偽一致反例）がないか調べます。反例が出た削減案は採用しません。
  3. **故障を分離する入力を合成する（合成）**: 複数の検証をまとめる入力値を設計し、違反検出だけでなく `archsig solve` が求める最小修復まで一意に定まるかを検算します。
