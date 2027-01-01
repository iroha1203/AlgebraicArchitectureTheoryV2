---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "実践ユースケース — ArchSig v0.6.1"
heading: "実践ユースケース集（全 13 シナリオ）"
eyebrow: "DOCS // USE CASES"
description: "ArchSig v0.6.1 の 13 の実践シナリオ：仕様検証、層構造、PR 差分影響分析、複数観測者トリアージ、Law 駆動 QA、本番セキュリティ監査、結合修復、3 枝並行 PR 合流、段階移行、TLA+ 連携。"
order: 263
llmsLabel: "ArchSig Docs: Practical Use Cases (JA)"
---

> **このページでわかること**: 日常の仕様チェック・層構造・PR 差分・競合整理から、修復・Law 駆動 QA・本番セキュリティ監査、さらに結合制約の無回帰修復・3 枝並行 PR 合流・段階移行・TLA+ 連携まで、共通の Law から選んで回せる全 13 シナリオを **3 段階** に整理しています。

下の 3 段階の早見表から、今の課題に近いシナリオを選んでください（各行から対応するシナリオ詳細へ直接移動できます）。同梱の 37 ケース一括検証コマンドは [クイックスタート](../../quickstart/)、AI エージェント向け SKILL の選び方は [同梱 SKILLs](../../skills/)、診断コードとスケーリング指針は [トラブルシューティング](../troubleshooting/) にあります。

## やりたいことから逆引きする早見表

### 第 1 段階: 日常開発の基本（仕様チェック・層構造・PR 差分・競合整理）

| シナリオ | 現場の課題・やりたいこと | 主コマンド | 推奨 SKILL |
| --- | --- | --- | --- |
| [シナリオ 1](#シナリオ-1-仕様書や業務ルールを実装コードが守っているか検証する) | 仕様書・設計規約・前提条件をコードが守っているか確認したい | `record`, `verify` | `archsig-spec-check` |
| [シナリオ 2](#シナリオ-2-レイヤードアーキテクチャの依存方向所有関係ファンアウト上限を守る) | レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守りたい | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| [シナリオ 5](#シナリオ-5-コード変更後の影響範囲を絞り込みリファクタリングの安全性を確かめる) | コード変更後に影響するルールだけ絞り込み、内部リファクタの安全性を確かめたい | `status`, `lock`, `diff --impact --changed-diff -`, `verify --from-diff`, `compose --internal-replace` | `archsig-diff-check` |
| [シナリオ 6](#シナリオ-6-静的解析llm-読解仕様書の食い違いを優先順位付けして潰す) | 静的解析・LLM 読解・複数観測者・仕様書の食い違いを優先順位付けして収束させたい | `record --candidate`, `triage`, `triage --compare`, `record --adopt`, `diff` | `archsig-spec-check` |

### 第 2 段階: 修復・品質保証（QA）・横断監査・段階検証

| シナリオ | 現場の課題・やりたいこと | 主コマンド | 推奨 SKILL |
| --- | --- | --- | --- |
| [シナリオ 3](#シナリオ-3-ルール違反の修正案を探し最小の変更範囲コストに絞る) | ルール違反を壊さず直す修正案を探し、最小の変更範囲・コストに絞りたい（複数個体の独立修復含む） | `solve`, `solve --each-violating`, `solve --optimize`, `solve --from`, `explain`, `verify --on` | `archsig-design-explore` |
| [シナリオ 13](#シナリオ-13-iac設定アプリ横断の本番セキュリティ監査と差分駆動-qa-テスト圧縮) | Terraform・K8s YAML・アプリ横断で本番セキュリティ監査（必須／推奨分離含む）し、QA 盲点検出・差分 QA 圧縮・上書き保護を回したい | `verify --include-optional`, `plan-obs --coverage`, `diff --impact --changed-diff -`, `plan-obs --test-cases --from-diff` | `archsig-spec-check` / `archsig-test-design` |
| [シナリオ 7](#シナリオ-7-コード全体を読まずに段階検証し操作や局所修正の安全性を確かめる) | 大規模コードを全部読まずに段階検証し、連続操作や局所修正の安全性を確かめたい | `verify`, `verify --all-words`, `verify --closed-scope`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| [シナリオ 9](#シナリオ-9-多言語マイクロサービス横断で整合性と-id-同一性を確認する) | Go・TypeScript・Rust 混在のサービス横断で整合性と ID 同一性を確認したい | `verify`, `triage --aliases` | `archsig-observe` |

### 第 3 段階: 高度なアーキテクチャ計算（結合修復・高次合流・将来耐性・段階移行・復元・TLA+）

| シナリオ | 現場の課題・やりたいこと | 主コマンド | 推奨 SKILL |
| --- | --- | --- | --- |
| [シナリオ 12](#シナリオ-12-結合制約の無回帰修復3-枝高次-pr-合流整数性不可能証明) | 結合制約のナイーブ修正を事前阻止し、3 枝並行 PR の高次意味コンフリクトと整数性不可能証明を検証したい | `solve --why-not`, `solve`, `compose --merge --law-module`, `solve --diagnose --rational-relax` | `archsig-design-explore` / `archsig-diff-check` |
| [シナリオ 4](#シナリオ-4-手元の変更案が通らない理由を突き止め将来の仕様変更に耐える設計を比べる) | 手元の変更案が通らない理由を突き止め、実装前に将来要求へ耐える設計を定量比較したい | `solve --why-not`, `solve --diagnose`, `solve --future-req --compare-law` | `archsig-design-explore` |
| [シナリオ 10](#シナリオ-10-複数チーム並行-pr-の合流と安全な段階移行を計画する) | 複数チーム・並行 PR を競合なく合流させ、危険な直接切替を排除した段階移行計画を組みたい | `compose`（`--assemble` / `--merge` / `--visibility` / `--migrate` / `--compare-reading`） | `archsig-design-explore` / `archsig-observe` |
| [シナリオ 8](#シナリオ-8-仕様が曖昧なレガシーコードを最小の調査で解明し整数制約の落とし穴を見抜く) | 仕様不明レガシーを最小質問木で解明し、入出力トレースから最小モデル復元・整数制約の罠を見抜きたい | `plan-obs --interpretation --adaptive`, `plan-obs --from-trace`, `solve` | `archsig-observe` |
| [シナリオ 11](#シナリオ-11-並行処理や条件付き状態遷移のデッドロック競合を-tlatlcで検証する) | 並行処理や数値ガード付き状態遷移のデッドロック・活性を TLA+（TLC）で往復検証し回帰テスト化したい | `tla export`, `tla ingest`, `plan-obs --test-cases --from-tla` | `archsig-observe` / `archsig-test-design` |

---

## シナリオ 1: 仕様書や業務ルールを実装コードが守っているか検証する

- **こんな場面で**: API 認証の前提条件、状態遷移ガード、Kubernetes × アプリ × DB の接続容量制約、TLS / Cookie のセキュリティ規約といった仕様・設計規約が実装コードで守られているか確かめたい。「特定の環境・状態のときだけ適用されるルール（例: `when s.env == Env.Prod`）」で誤検出を出したくない。
- **進め方**:
  1. 静的解析・AI エージェント・人間がコードから読み取った事実を `archsig record`（1 件ずつ、または `--batch <FILE|->` で一括投入）で `.archmap` に記録します。行番号アンカーと `archsig.lock` は自動で管理されます。
     ```sh
     archsig record --map maps/deploy.archmap --snapshot v1 \
       --origin sa_k8s --mode observed --via static_analysis --at deploy/api.yaml:1-6 \
       --subject api_prod:ProdService --set env=Env.Prod --set replicas=8 \
       --set pool_per_replica=15 --set db_max_conns=120 \
       --set tls_enforced=true --set cookie_samesite=SameSite.Strict
     ```
  2. `archsig verify --snapshot v1 -H` を実行します。ルールを満たしていれば `established`（exit `0`）、`when` 条件に当てはまらない対象（例: `env = Env.Dev`）は `not_applicable` と区別されます。
  3. レイヤー横断の違反（`replicas * pool_per_replica > db_max_conns` の接続枯渇や `cookie_samesite` 弱体化など）を `v2` に記録して `archsig verify --snapshot v2` を実行すると、`refuted`（exit `1`）と 1-based の該当行範囲（`findings[].locations`）が返ります。

## シナリオ 2: レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守る

- **こんな場面で**: `Api -> App -> Domain -> Infra` のような層構成で、「`Domain` から `Infra` への直接依存を禁止する」「モジュールごとの依存先上限を守る」「必須タグを持たせる」といった構造ルールをチェックし、上限超過時の最小修正案も出したい。
- **進め方**:
  1. **構造とルールを定義し、観測を記録する**: `*.atoms` で層（`data Layer`）、所有関係（`Owned<Module, self>`）、逆参照（`Ref<System>`）、有向辺（`arrow Dependency`）、集合・マップ（`Set<Text>` / `Map<Layer, Z>`）を定義し、`*.law` で `match`・`forall`・`exists` を使って層順序と上限ルールを書き、観測したモジュールと依存辺を `*.archmap` に記録します。
  2. **正常な状態を確認する**: `archsig verify --snapshot v1` で `established`（exit `0`）を確認します。
  3. **禁止された依存を見つける**: `Domain -> Infra` が入った `v2_bad_edge` に `archsig verify --snapshot v2_bad_edge` を実行すると、`refuted`（exit `1`）で `LayerRules.layered_integrity` の違反と 1-based の該当行範囲が出ます。
  4. **最小の上限調整案を出す**: `v3_limit_over` に `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` を実行すると、`layer` と `host` を固定したまま `Module.limit` を直す候補（exit `0`）を計算します。

## シナリオ 3: ルール違反の修正案を探し、最小の変更範囲・コストに絞る

- **こんな場面で**: ルール違反が見つかったが、触ってよい設定や項目は限られている。既存のルールを壊さない修正案をいくつか比べ、変更差分・範囲・コストが最小の案を選んでからコードを直したい。また、複数サービス・複数個体が同時に違反しているときに、独立修復できる個体群を 1 回の実行でまとめてパッチ化したい。
- **進め方**:
  1. **修正候補を出す**: `archsig solve --change Rules.fix_pair --snapshot v0` で、全ルールを満たす修正案を番号つきハンドル `h_...#0, #1, ...` として取得します（ベースライン維持で変更差分が最小の候補が優先され、`Bool`/有限 `data` と `Z`/`Q`/`Fp` の混在や非線形制約にも対応）。
  2. **中身を確認して再検証する**: `archsig show h#0` で変更値を見て、`archsig explain h -H` で根拠を確認し、`archsig verify --on h#0` で元ルールがすべて通ることを事前に確かめます。
  3. **変更範囲とコストを最小化し具体パッチへ実体化する**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` で最小変更範囲・コストのパレート最適案を比較し、選んだ候補を `archsig solve --from <pareto>#0` で具体パッチへ展開して再検証できます。
  4. **複数個体の同時違反を一括独立修復する**: 単一エンティティ引数の `change` に対し複数個体が同時に違反している場合は `--each-violating` を使います。違反個体を自動抽出して（`--jobs` 決定論並列に）個別修復・合成し、フルスナップショット上で全対象不変条件を再評価した単一ハンドルを返します（結合制約違反や修復不能個体がある場合は fail-closed で停止）：
     ```sh
     archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H
     ```

## シナリオ 4: 手元の変更案が通らない理由を突き止め、将来の仕様変更に耐える設計を比べる

- **こんな場面で**: 自分が考えた修正案が弾かれた理由を漏れなく知りたい。また、そもそも今の制約で直せるのか、将来の仕様変更（新税率など）に強いのは現行設計と代替設計のどちらか、実装前に判断したい。
- **進め方**:
  1. **却下理由をすべて表示する**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` を実行すると、`fix`・`allow`・`goal`・`invariant` のどれに反しているかを途中で止めずにすべて返します（未観測を仮定したいときは `=missing` も指定可）。
  2. **解がない原因と設計の脆さを調べる**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` で「解なし」の証拠と矛盾する最小ルール群を特定します。解がある場合でも、ルールどうしが冗長・脆く重なっていれば警告が出ます。
  3. **将来の要求変更への強さを比べる**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` で、現行設計（`Rules`）と代替設計（`AltRules`）の耐性を比べます。

## シナリオ 5: コード変更後の影響範囲を絞り込み、リファクタリングの安全性を確かめる

- **こんな場面で**: 機能追加やリファクタリングでコードが変わった。古くなった観測や影響するルールだけをハンク行粒度で素早く洗い出し、増分再検証と前後比較、さらに公開 API を変えない内部差し替えの安全性まで確かめたい。
- **進め方**:
  1. **ズレを検知する**: `archsig status --freshness` を実行すると、単なる行移動（`line_shifted`）と中身の変化（`stale_content`）を区別して報告します（exit `1`）。通常の `archsig lock` はズレたアンカーを勝手に上書きしません。
  2. **行移動だけを自動で追従する**: `archsig lock --relocate` で、中身が変わっていない行移動だけを `.archmap` と `archsig.lock` にまとめて反映します。
  3. **Unified Diff ハンク行粒度で影響ルールを絞り、増分再検証・前後比較を行う**: PR やローカル変更では `git diff -U0` を `diff --impact --changed-diff -` へ渡すことで、登録アンカーと区間が重なる宣言だけを精密に抽出できます（アンカー外の変更は不要に巻き込まず `unmodeled_changed_path` として分離報告）。続けて `verify --from-diff <h_dif>` で影響宣言だけを再評価し、新スナップショットを記録したら `archsig diff v0 v1 [--snf-reuse]` で解消（`invariant_fixed`）や退行（`invariant_regression`）を確認します。
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig verify --from-diff <h_dif> [--baseline <h_ver_base>] -H
     ```
     > 軽量な単一スカラー不変条件だけの小規模モデルでは全件 `verify` 自体が高速なため、ベースライン読込固定費が支配的になることがあります。増分経路はペアワイズ・多重全称評価を含む高負荷モデルでの高速化や、`plan-obs --test-cases --from-diff` による QA テスト仕様圧縮で特に大きな効果を発揮します。
  4. **公開 API を固定した内部差し替えを検証する**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` で、外部から見える保証を保ったまま内部実装を置き換えられるか確認します。

## シナリオ 6: 静的解析・LLM 読解・仕様書の食い違いを優先順位付けして潰す

- **こんな場面で**: コンパイラや Linter の出力、AI のコード読解、仕様書の内容が食い違っている。あるいは複数の担当者・独立した LLM 観測者の判定が曖昧な意味スロットで割れてしまった。確認すべき最小箇所を優先度付きで絞り込み、人間が確定した判断を安全に昇格させたい。
- **進め方**:
  1. **未確定の読解候補を分離記録する**: 確定前の読解結果や食い違う値（数値・`Bool`・有限 enum・有限 `Text` 候補を含む）を `--candidate` で記録し、`static_analysis` と `llm_candidate` を明確に分けます。
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. **単一スナップショットの競合整理または複数観測者のスナップショット比較を実行する**:
     - 単一スナップショット内の候補競合: `archsig triage --snapshot v1` で矛盾を引き起こしている最小セット（MUS）と確認優先順位（`high_llm_candidate` を最優先、1-based 行範囲つき）を抽出します。
     - 複数観測者のスナップショット比較: `archsig triage --compare obs_auditor obs_architect obs_qa` で値・由来・`verify` 判定を比較します。一致時は `established`（exit `0`）、分裂時は判定反転を伴うスロットを最優先で抽出し採用候補（3 観測者以上の多数決案を含む）を提示します。
     ```sh
     archsig triage --compare obs_auditor obs_architect obs_qa -H
     ```
  3. **人間が確認した判断を `human_adopted` へ昇格して差分検証する**: 該当行と運用前提を確認したら、`record --adopt` で候補を `observed via human_adopted` として原子追記し（競合候補も自動整理）、`diff` で解消を確かめます。
     ```sh
     archsig record --map maps/cfg.archmap --adopt <h_tri>#0 \
       --snapshot v2 --extends v1 --origin human_adjudicated
     archsig diff v1 v2 -H
     ```
     （単発の候補除去には `record --remove candidate` も利用できます。）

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
  1. **複数解釈を切り分ける最小の調査計画を作る**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` で確認コスト順の計画と適応的決定木を作ります。合う解釈が 0 件なら空ファイバー（`empty_interpretation_fiber`）として `undetermined` を返し、誤って合格にしません。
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

- **こんな場面で**: 複数ワーカーの競合や数値条件つきの状態遷移で起きるデッドロック・安全性／活性違反をモデル検査で潰したいが、TLA+ 仕様を手書きで二重管理したくない。反例が見つかったらそのまま回帰テスト仕様にしたい。
- **進め方**:
  1. **モデル検査が必要な箇所を自動で見つける**: 数値比較を含む `when` ガード付き `operation`（例: `d >= 1`）に `archsig verify --all-words` を実行すると、`guarded_operation_requires_model_check`（exit `2`）とともに `tla export` の案内が返ります（`Bool` や有限 enum のみのガードは TLC なしで直接判定）。
  2. **TLA+ 仕様を自動生成する**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` で `.tla`・`.cfg`（既定でデッドロック検査有効、`--no-check-deadlock` で無効化可）・`tla-mapping.json` を出力します。
  3. **TLC の結果を ArchSig に取り込み回帰テスト化する**: TLC を実行したあと `archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` で反例トレース（`refuted`）または有限範囲での通過結果（`established`、`proof_scope.bounded = true`）を `.archmap` に戻します。反例が返った場合は `archsig plan-obs --test-cases --from-tla <tla_handle> -H` で再現回帰テスト仕様（`TC-TLA-01`）へ自動変換できます。詳しくは [TLA+ 双方向連携](../tla/) をご覧ください。

## シナリオ 12: 結合制約の無回帰修復・3 枝高次 PR 合流・整数性不可能証明

- **こんな場面で**: API ゲートウェイ・認証・DB のタイムアウト連鎖のように、1 つの局所修正が別サービスの SLA 上限を壊す結合制約を扱いたい。また、2 本ずつなら通る 3 本以上の並行 PR の全体合流や、「有理数なら解けるが整数では成立しない」シャード配置要求を証拠付きで切り分けたい。
- **進め方**:
  1. **局所修正の副作用を編集前に確認する**: `archsig verify --snapshot v1_bug --law-module TimeoutPolicy -H` で結合違反（`deadline_budget`, `db_pool_band`）が出たら、手元の修正案を `--why-not` で検査します。
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy \
       --why-not t1.auth_ms=210,t1.db_ms=40 -H
     ```
     ArchSig は exit `1` で、新たに壊れる `auth_sla_cap` と未解消の `db_pool_band` を途中で止めずにすべて報告します。
  2. **全制約を同時成立させるパッチを合成・再検証する**: `solve` で結合制約を満たす候補を算出し、`verify --on` で無回帰を事前に確認してからソースを編集します。
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy -H
     archsig verify --on <h_sol>#0 --law-module TimeoutPolicy -H
     ```
  3. **2 枝では通る 3 枝高次 PR 衝突を検知する**: 互いに素な 3 本の PR ハンドル（`h1#0`, `h2#0`, `h3#0`）について、2 本の合流は通過しても 3 本同時合流は全体予算超過（`merged_invariant_violated`）で即座に検知します。`--law-module` を使えば共通ベース規約だけの部分合流可否も切り分けられます。
     ```sh
     archsig compose --merge <h1#0> <h2#0> --law-module PoolBudgetPolicy -H           # exit 0
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolBudgetPolicy -H   # exit 1
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolFloorsOnly -H     # exit 0
     ```
  4. **整数性ギャップの不可能性を分離報告する**: 奇数シャードを整数 `Z` 上で 2 等分できない要求に対し、`--diagnose --rational-relax` は `refuted`（exit `1`）と素数冪／SNF 障害を返しつつ、参考有理緩和解を分けて提示します。
     ```sh
     archsig solve --change ShardPolicy.rebalance_shards --snapshot v1_bug \
       --law-module ShardPolicy --diagnose --rational-relax -H
     ```

## シナリオ 13: IaC・設定・アプリ横断の本番セキュリティ監査と差分駆動 QA テスト圧縮

- **こんな場面で**: Terraform（`infra/storage.tf`）、Kubernetes YAML（`deploy/app.yaml`）、TypeScript ミドルウェア（`src/session.ts`）にまたがる本番セキュリティ基準を 1 つの Law で継続監査し、必須ゲートと推奨警告の分離、QA カバレッジ盲点の抽出、PR 差分に絞ったテスト仕様圧縮、静的解析事実の誤上書き防止まで自動化したい。
- **進め方**:
  1. **必須要件と推奨チェックを分けて横断監査する**: 必須ゲートを `invariant required`、推奨・開発既定値チェックを `invariant optional` として宣言し、`archsig lock` でロックを作成したうえで `verify --include-optional --locked` を実行します。必須違反は Terraform・YAML・TypeScript の 1-based 行範囲付きで exit `1`、推奨差分は非ブロッキング `warning` として報告されます。
     ```sh
     archsig lock
     archsig verify --snapshot v_dev_defaults --include-optional --locked -H
     ```
  2. **Law 駆動 QA テスト仕様と観測盲点を診断する**: Law から境界・分割・ガードのテスト仕様を自動導出し、`--coverage` で公開観測面から見抜けない違反ペア（`fiber_unseparated`）と最小追加観測項目を特定します。
     ```sh
     archsig plan-obs --test-cases --snapshot v2_hardened -H
     archsig plan-obs --coverage --snapshot v2_hardened --expose HardeningLaw.session_surface -H
     ```
  3. **PR 差分に関係するテスト仕様だけへ圧縮する**: スナップショット起点オリジンを変更頻度の低いマニフェスト（例: `config/manifest.yaml`）に置き、`git diff -U0` を `diff --impact --changed-diff -` へ渡してアンカー外ハンクの波及を防ぎます。続けて `plan-obs --test-cases --from-diff` をつなぐと、変更ファイルに関係するルールのテスト仕様だけに絞り込めます。
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig plan-obs --test-cases --from-diff <h_dif> --snapshot v2_hardened -H
     ```
  4. **異なる取得手段による上書き防止で観測ゆらぎを遮断する**: `static_analysis` で確定したスロットへ異なる値の `llm_candidate` を上書きしようとすると exit `65`（`cross_origin_overwrite_blocked`）で自動遮断され、`--candidate` ＋ `archsig triage`（または `triage --compare` → `record --adopt`）による安全な競合解決へ誘導されます。
