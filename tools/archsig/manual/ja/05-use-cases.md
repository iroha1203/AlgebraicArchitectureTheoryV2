# 第 5 章: 実践利用ケース集（全 13 シナリオ）

[← 第 4 章: 入出力の仕組みと読み方](04-inputs-and-outputs.md) | [目次へ戻る](README.md) | [第 6 章: CLI コマンドリファレンスへ進む →](06-cli-and-queries.md)

日常開発の仕様チェック・層構造・PR 差分といった基本ワークフローから、Law 駆動 QA テスト設計・越境監査・結合制約の無回帰修復・3 枝並行 PR 合流・段階移行・TLA+ 連携といった高度な実戦課題まで、全 13 シナリオを **3 段階** に整理しています。同梱の [アセット検証スクリプト](../../skills/_shared/scripts/verify-assets.sh) で全アセット（UC-1〜UC-12 および `profile-production-hardening`）をそのまま手元で再現できます。高度な診断コードと大規模チューニング指針は [第 7 章](07-troubleshooting.md) を参照してください。

## やりたいことから逆引きする早見表

### 第 1 段階: 日常開発の基本（仕様チェック・層構造・PR 差分・競合整理）

| # | 現場の課題・やりたいこと | シナリオ | 主コマンド | 推奨 SKILL |
| ---: | --- | --- | --- | --- |
| 1 | 仕様書・設計規約・前提条件をコードが守っているか確認したい | [シナリオ 1](#シナリオ-1-仕様書や業務ルールを実装コードが守っているか検証する) | `record`, `verify` | `archsig-spec-check` |
| 2 | レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守りたい | [シナリオ 2](#シナリオ-2-レイヤードアーキテクチャの依存方向所有関係ファンアウト上限を守る) | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| 5 | コード変更後に影響するルールだけ絞り込み、内部リファクタの安全性を確かめたい | [シナリオ 5](#シナリオ-5-コード変更後の影響範囲を絞り込みリファクタリングの安全性を確かめる) | `status`, `lock`, `diff --impact --changed-diff -`, `verify --from-diff`, `compose --internal-replace` | `archsig-diff-check` |
| 6 | 静的解析・LLM 読解・複数観測者・仕様書の食い違いを優先順位付けして収束させたい | [シナリオ 6](#シナリオ-6-静的解析llm-読解仕様書の食い違いを優先順位付けして潰す) | `record --candidate`, `triage`, `triage --compare`, `record --adopt`, `diff` | `archsig-spec-check` |

### 第 2 段階: 修復・品質保証（QA）・越境監査・段階検証

| # | 現場の課題・やりたいこと | シナリオ | 主コマンド | 推奨 SKILL |
| ---: | --- | --- | --- | --- |
| 3 | ルール違反を壊さず直す修正案を探し、最小の変更範囲・コストに絞りたい（複数個体の独立修復含む） | [シナリオ 3](#シナリオ-3-ルール違反の修正案を探し最小の変更範囲コストに絞る) | `solve`, `solve --each-violating`, `solve --optimize`, `solve --from`, `explain`, `verify --on` | `archsig-design-explore` |
| 13 | Terraform・K8s YAML・アプリ越境で本番硬化監査（必須／推奨分離含む）し、QA 盲点検出・差分 QA 圧縮・上書き保護を回したい | [シナリオ 13](#シナリオ-13-iac設定アプリ越境の本番硬化監査と差分駆動-qa-テスト圧縮) | `verify --include-optional`, `plan-obs --coverage`, `diff --impact --changed-diff -`, `plan-obs --test-cases --from-diff` | `archsig-spec-check` / `archsig-test-design` |
| 7 | 大規模コードを全部読まずに段階検証し、任意長操作や局所修正の安全性を確かめたい | [シナリオ 7](#シナリオ-7-コード全体を読まずに段階検証し操作や局所修正の安全性を確かめる) | `verify`, `verify --all-words`, `verify --closed-scope`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| 9 | Go・TypeScript・Rust 混在のサービス横断で整合性と ID 同一性を確認したい | [シナリオ 9](#シナリオ-9-多言語マイクロサービス横断で整合性と-id-同一性を確認する) | `verify`, `triage --aliases` | `archsig-observe` |

### 第 3 段階: 高度なアーキテクチャ計算（結合修復・高次合流・将来耐性・段階移行・復元・TLA+）

| # | 現場の課題・やりたいこと | シナリオ | 主コマンド | 推奨 SKILL |
| ---: | --- | --- | --- | --- |
| 12 | 結合制約のナイーブ修正を事前阻止し、3 枝並行 PR の高次意味コンフリクトと整数性不可能証明を検証したい | [シナリオ 12](#シナリオ-12-結合制約の無回帰修復3-枝高次-pr-合流整数性不可能証明) | `solve --why-not`, `solve`, `compose --merge --law-module`, `solve --diagnose --rational-relax` | `archsig-design-explore` / `archsig-diff-check` |
| 4 | 手元の変更案が通らない理由を突き止め、実装前に将来要求へ耐える設計を定量比較したい | [シナリオ 4](#シナリオ-4-手元の変更案が通らない理由を突き止め将来の仕様変更に耐える設計を比べる) | `solve --why-not`, `solve --diagnose`, `solve --future-req --compare-law` | `archsig-design-explore` |
| 10 | 複数チーム・並行 PR を競合なく合流させ、危険な直接切替を排除した段階移行計画を組みたい | [シナリオ 10](#シナリオ-10-複数チーム並行-pr-の合流と安全な段階移行を計画する) | `compose`（`--assemble`/`--merge`/`--visibility`/`--migrate`/`--compare-reading`） | `archsig-design-explore` / `archsig-observe` |
| 8 | 仕様不明レガシーを最小質問木で解明し、入出力トレースから最小モデル復元・整数制約の罠を見抜きたい | [シナリオ 8](#シナリオ-8-仕様が曖昧なレガシーコードを最小の調査で解明し整数制約の落とし穴を見抜く) | `plan-obs --interpretation --adaptive`, `plan-obs --from-trace`, `solve` | `archsig-observe` |
| 11 | 並行処理や数値ガード付き状態遷移のデッドロック・活性を TLA+（TLC）で往復検証し回帰テスト化したい | [シナリオ 11](#シナリオ-11-並行処理や条件付き状態遷移のデッドロック競合を-tlatlcで検証する) | `tla export`, `tla ingest`, `plan-obs --test-cases --from-tla` | `archsig-observe` / `archsig-test-design` |

---

## シナリオ 1: 仕様書や業務ルールを実装コードが守っているか検証する

- **こんな場面で**: API 認証の前提条件、状態遷移ガード、サービス設定や業務データの上限・整合といった仕様・設計規約が実装コードで守られているか確認したい。「特定状態のときだけ適用されるルール」で不要な誤検出を出したくない（同梱の最小文法サンプル `uc1-basic-rules` では `Invoice` の上限・整合ルールを題材に基本操作を示します）。
- **サンプルアセット**: `skills/_shared/assets/uc1-basic-rules/`
- **進め方**:
  1. 対象コードから読み取った事実を `archsig record`（単発または `--batch <FILE|->` の一括投入）で記録します。ソース行範囲と `archsig.lock` は自動で紐づきます。
     ```sh
     archsig record --map maps/billing.archmap --snapshot v1 \
       --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
       --subject inv_ok:Invoice --set ...
     ```
  2. `archsig verify --snapshot v1 -H` を実行します。ルールに適合していれば `established`（exit `0`）、`when` 前提に当てはまらない対象は `not_applicable` として区別されます。
  3. 上限超過などの変更を差分スナップショット `v2` に記録して `archsig verify --snapshot v2` を実行すると、`refuted`（exit `1`）とともに違反箇所の 1-based 実ファイル行範囲（`findings[].locations`）が返ります。

## シナリオ 2: レイヤードアーキテクチャの依存方向・所有関係・ファンアウト上限を守る

- **こんな場面で**: `Api` → `App` → `Domain` → `Infra` のような層構造で、「`Domain` から `Infra` への直接依存を禁止する」「各モジュールのファンアウト上限を守る」「必須タグを持つ」といった構造ルールを継続的に検査し、上限超過時の最小修正案も求めたい。
- **サンプルアセット**: `skills/_shared/assets/uc10-layered-architecture/`
- **進め方**:
  1. **構造と層ルールを宣言する**: `schemas/layered.atoms` で層（`data Layer`）、所有関係（`Owned<Module, self>`）、逆参照（`Ref<System>`）、有向依存辺（`arrow Dependency`）、集合・マップ（`Set<Text>` / `Map<Layer, Z>`）を定義し、`laws/layered.law` で `match`・`forall`・`exists` を用いて層順序と上限ルールを記述します。
  2. **正常構成を確認する**: `archsig verify --snapshot v1` で `established`（exit `0`）を確認します。
  3. **禁止依存を検出する**: `Domain -> Infra` の依存が入った `v2_bad_edge` に `archsig verify --snapshot v2_bad_edge` を実行すると、`refuted`（exit `1`）で `LayerRules.layered_integrity` の違反と 1-based の該当ソース行範囲を報告します。
  4. **上限超過の修復案を求める**: `v3_limit_over` に `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` を実行すると、`layer` と `host` を固定したまま `Module.limit` を調整する候補解（exit `0`）を算出します。

## シナリオ 3: ルール違反の修正案を探し、最小の変更範囲・コストに絞る

- **こんな場面で**: 仕様違反が見つかったが、触ってよい設定やフィールドは限られている。既存のルールを壊さずに直せる具体的な修正案をいくつか比較し、変更箇所やコストが最小の案を選んでからコードへ反映したい。また、複数サービス・複数エンティティが同時に違反しているときに、独立修復できる個体群を 1 回の実行でまとめてパッチ化したい。
- **サンプルアセット**: `skills/_shared/assets/uc3-solve-optimize-future/`
- **進め方**:
  1. **修正候補を探索する**: `archsig solve --change Rules.fix_pair --snapshot v0` を実行すると、制約を満たす修正案がインデックス付きハンドル `h_...#0, #1, ...` として返ります（ベースライン維持で変更差分が最小の候補が優先され、`Bool`/有限 `data` と `Z`/`Q`/`Fp` の混在パラメータや非線形制約にも対応）。
  2. **根拠を確認し、適用前に元ルール上で再検証する**: `archsig show h#0` で割当値を確認し、`archsig explain h -H` で根拠・適用範囲を確認したうえで、`archsig verify --on h#0` を実行して全ルールが通ることを事前に確かめます。
  3. **変更範囲とコストを最小化し具体パッチへ実体化する**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` で最小変更範囲・コストのパレート最適案を比較し、選んだ候補を `archsig solve --from <pareto>#0` で具体パッチへ展開して再検証できます。
  4. **複数個体の同時違反を一括独立修復する**: 単一エンティティ引数の `change` に対し複数個体が同時に違反している場合は、`--each-violating` を使います。違反個体を自動抽出して（`--jobs` 決定論並列に）個別修復・合成し、フルスナップショット上で全対象不変条件を再評価した単一ハンドルを返します（結合制約違反や修復不能個体がある場合は fail-closed で停止）。
     ```sh
     archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H
     ```

## シナリオ 4: 手元の変更案が通らない理由を突き止め、将来の仕様変更に耐える設計を比べる

- **こんな場面で**: 自分が考えた修正案がルールに弾かれたが、どの制約に引っかかっているのかはっきり知りたい。また、「そもそも今の制約では直せないのでは？」「次期リリースで新税率などの仕様変更が来たとき、現行設計と代替設計のどちらが耐えられるか？」をコードを書く前に判断したい。
- **サンプルアセット**: `skills/_shared/assets/uc3-solve-optimize-future/`
- **進め方**:
  1. **手元の具体案が却下される理由を一括確認する**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` を実行すると、指定した値だけを当てはめた場合に `fix`・`allow`・`goal`・`invariant` のどれに違反しているかを途中で止めずにすべて報告します（未観測を仮定したい場合は `=missing` も指定可能）。
  2. **そもそも解が存在しない原因と設計の脆さを診断する**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` を実行すると、「解なし」の検算証拠と矛盾し合う最小ルール群を特定します。共通解が存在する場合でも、複数ルールが冗長・脆く重なっていれば警告を出します。
  3. **将来の要求変更に対する耐性を設計案どうしで比べる**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` を実行すると、将来追加されそうな要件に対して現行設計（`Rules`）と代替設計（`AltRules`）のどちらが対応しやすいか比較できます。

## シナリオ 5: コード変更後の影響範囲を絞り込み、リファクタリングの安全性を確かめる

- **こんな場面で**: 機能追加やリファクタリングでソースコードが変わった。全ルールをやり直すのではなく「古くなった観測」と「影響を受けるルール」だけを素早く見つけたい。また、公開インターフェースを変えずに内部実装を差し替えても安全か確認したい。
- **サンプルアセット**: `skills/_shared/assets/uc4-freshness-diff-replace/`
- **進め方**:
  1. **陳腐化を検出する**: `archsig status --freshness` を実行すると、行位置だけずれた箇所（`line_shifted`）と中身が書き換わった箇所（`stale_content`）を区別して報告します（exit `1`）。この状態で通常の `archsig lock` は既存アンカーを無断上書きせず安全停止します。
  2. **行移動だけを安全に追従する**: `archsig lock --relocate` で、内容が変わっていない行移動だけを `.archmap` と `archsig.lock` の双方へ原子的に追従します。
  3. **Unified Diff ハンク行粒度で影響ルールを絞り込み、増分再検証・前後比較を行う**: PR やローカル変更では `git diff -U0` を `diff --impact --changed-diff -` へ渡すことで、登録アンカーと区間が重なる宣言だけを精密に抽出できます（アンカー外の変更は不要に巻き込まず `unmodeled_changed_path` として分離報告）。続けて `verify --from-diff <h_dif>` で影響宣言だけを再評価し、修正後のスナップショットを記録したら `archsig diff v0 v1 [--snf-reuse]` で解消（`invariant_fixed`）や退行（`invariant_regression`）を確認します。
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig verify --from-diff <h_dif> [--baseline <h_ver_base>] -H
     ```
     > 軽量な単一スカラー不変条件だけの小規模モデルでは全件 `verify` 自体が高速なため、ベースライン読込固定費が支配的になることがあります。増分経路はペアワイズ・多重全称評価を含む高負荷モデルでの高速化や、`plan-obs --test-cases --from-diff` による QA テスト仕様圧縮で特に大きな効果を発揮します。
  4. **公開 API を固定した内部差し替えを検証する**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` で、外部から見える振る舞いを保ったまま内部実装を置き換えられるか確認します。

## シナリオ 6: 静的解析・LLM 読解・仕様書の食い違いを優先順位付けして潰す

- **こんな場面で**: コンパイラや Linter の出力、AI のコード読解結果、仕様書の記述が食い違っている。あるいは、複数の担当者や独立した LLM 観測者（セキュリティ監査役・アーキテクト・QA など）が同じコードベースを読んだ結果、曖昧な意味スロットで判定が割れてしまった。確認すべき最小箇所を優先度付きで絞り込み、人間が確定した判断を安全に昇格させたい。
- **サンプルアセット**: `skills/_shared/assets/uc5-triage-conflicts/`
- **進め方**:
  1. **未確定の読解候補を分離記録する**: 確定前の読解結果や食い違う値（数値・`Bool`・有限 enum・有限 `Text` 候補を含む）を `--candidate` として記録します（`via static_analysis` と `via llm_candidate` を明確に分離）。
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. **競合トリアージまたは複数観測者スナップショット比較を実行する**:
     - 単一スナップショット内の候補競合: `archsig triage --snapshot v1` を実行すると、矛盾を引き起こしている最小セット（MUS）と確認優先順位（`high_llm_candidate` を最優先、1-based 実コード行範囲付き）が返ります。
     - 複数観測者のスナップショット比較: `archsig triage --compare obs_auditor obs_architect obs_qa` を実行すると、スナップショット間の値・由来の差分と `verify` 判定を比較し、一致時は `established`（exit `0`）、分裂時は `established`/`refuted` の判定反転を伴うスロットを最優先で抽出して採用候補（3 観測者以上の多数決案を含む）を提示します。
     ```sh
     archsig triage --compare obs_auditor obs_architect obs_qa -H
     ```
  3. **人間が確認した判断を `human_adopted` へ昇格して差分検証する**: 該当行と運用前提（例: 直接 HTTP か TLS プロキシ前提か）を人間が確認したら、`record --adopt` で `triage` / `triage --compare` の候補を `observed via human_adopted` として原子追記します（対象スロットの競合候補も自動整理されます）。
     ```sh
     archsig record --map maps/cfg.archmap --adopt <h_tri>#0 \
       --snapshot v2 --extends v1 --origin human_adjudicated
     archsig diff v1 v2 -H
     ```
     `archsig diff v1 v2 -H` で競合が解消し `established` になったことを確認できます（単発の候補除去には `record --remove candidate` も利用できます）。

## シナリオ 7: コード全体を読まずに段階検証し、操作や局所修正の安全性を確かめる

- **こんな場面で**: 大規模リポジトリを最初から全部読む時間がない。分かっている事実だけで今すぐ判定できる部分を出し、「次にどこを読めば結論が確定するか」だけ知りたい。また、状態更新を何度繰り返しても安全か、公開 API の外側を変えずに局所だけで直せるかも確認したい。
- **サンプルアセット**: `skills/_shared/assets/uc2-partial-safety-closed/`
- **進め方**:
  1. **不足箇所を特定して必要な所だけ読む**: 未観測値（`missing`）がある状態で `archsig verify --snapshot v_miss` を実行すると、推測で埋めず `undetermined`（exit `2`）と `missing_slots[]` を返します。続けて `archsig plan-obs --from <handle>` を実行すると、結論を確定するために次に確認すべき最小の箇所が分かります。
  2. **未確認候補の矛盾を絞り込む**: 複数の未確認候補が食い違っている場合（`v_part`）は、矛盾の原因になっている最小の候補セット（MUS）を自動で絞り込みます。
  3. **連続操作しても壊れないか確認する**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` で、操作を任意の回数繰り返してもルールが保たれるか（壊れる場合は最短の失敗手順と安全領域）を計算します（無ガード遷移および `Bool`/有限 `data`/`Option`/タプル条件付き遷移に対応）。
  4. **公開 API を固定したまま局所だけで直せるか判定する**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` で、外部境界を変えずに局所変更だけで修復可能か（不可能な場合はその根拠と実コード位置）を確認します。

## シナリオ 8: 仕様が曖昧なレガシーコードを最小の調査で解明し、整数制約の落とし穴を見抜く

- **こんな場面で**: 仕様書が古く複数の解釈が並立しているレガシーコードや、内部実装を追いにくいブラックボックス処理がある。最小の確認コストでどの解釈が正しいか絞り込みたい。また、金額・個数・ステップ数など「整数でしか設定できない値」のせいで修正が不可能なケースを事前に見抜きたい。
- **サンプルアセット**: `skills/_shared/assets/uc9-plan-obs-trace-int/`
- **進め方**:
  1. **複数解釈を切り分ける最小の確認計画を立てる**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` を実行すると、確認コスト順の観測計画と適応的な分岐手順（どの項目を見れば解釈が確定するか）が得られます。観測と整合する解釈が 0 件なら「空ファイバー」として `undetermined` を返し、誤って「全解釈で成立」と判定しません。
  2. **入出力ログからブラックボックスの最小モデルを復元する**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` で、観測済みトレースと整合する最小の状態遷移モデルを復元できます（`--compare` で既存ルールとの違いを生む最短入力列も検出できます）。
  3. **「分数なら解けるが整数では解けない」落とし穴を検知する**: `Z`（整数）型フィールドに対する `archsig solve --change CellZR.fix_z --target CellZR.odd_z`（例: `2 * z == 1`）では、有理数解で誤魔化さず「整数解なし（`refuted`）」と検算証拠を返します。

## シナリオ 9: 多言語・マイクロサービス横断で整合性と ID 同一性を確認する

- **こんな場面で**: Go・TypeScript・Rust など複数言語のサービスが連携しており、言語別の Linter ではサービス間の設計整合を検証できない。また、別サービスにある 2 つのエンティティや ID を同じものとして統合してよいかも判断したい。
- **サンプルアセット**: `skills/_shared/assets/uc7-multilang-aliases/`
- **進め方**:
  1. **言語に依存せず共通ルールで検証する**: `.go`・`.ts`・`.rs` の実ファイル行アンカーを共通スキーマ（`.atoms`）へ記録して `archsig verify` を実行すると、実装言語の違いによらず同一の設計ルールで一貫して判定できます。
  2. **別名・ID 統合の妥当性を確かめる**: `candidate alias u1 == b1` を記録したうえで `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias` を実行します。操作の前提条件（`when` ガード）や外部から見える振る舞いが食い違う場合は統合を拒否（`refuted`）し、分離する反例や正規化上の注意点を報告します。

## シナリオ 10: 複数チーム・並行 PR の合流と、安全な段階移行を計画する

- **こんな場面で**: 複数チームが担当領域ごとにモデルを持っている、複数の PR が並行して進んでいる、あるいは旧仕様から新仕様へ無停止で段階移行したい。合流時の競合、共有不足の公開インターフェース、移行ステップ数や一時ブリッジの制約、粗い仕様と細かい実装のズレをまとめて検証したい。
- **サンプルアセット**: `skills/_shared/assets/uc6-compose-migrate/`
- **進め方**:
  1. **チーム別の観測モデルを統合する**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` で担当別スナップショットを 1 つのモデルに統合します。
  2. **並行 PR が競合せず合流できるか確認する**: `archsig compose --merge <h1#0> <h2#0>` で複数の修正ハンドルが互いに壊し合わずに合流できるか検証します（3 本以上の PR や可逆プロトコルの往復整合にも対応）。
  3. **公開インターフェースの不足を見つける**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` で、現在の公開情報だけでは判定できない抜け（偽一致の反例）と、最小限追加公開すべき項目を求めます。
  4. **安全な段階移行ルートを計画する**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` で、同時変更幅やステップ上限を守りながら最終状態へ移行する経路を探索します（有限ステップだけ見て安全と誤認せず、全体整合の障害も検出します）。
  5. **粗い仕様と細かい実装の解像度差を検査する**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` で、抽象化や剰余計算によって条件ガードのすり抜けや振る舞いの食い違いが起きないか確認します。

## シナリオ 11: 並行処理や条件付き状態遷移のデッドロック・競合を TLA+（TLC）で検証する

- **こんな場面で**: 複数ワーカーの競合や数値条件付きの遷移など、インターリービングによるデッドロックや不変条件違反をモデル検査で潰したい。しかし TLA+ 仕様を手書きしてコードと二重管理するのは避けたい。
- **サンプルアセット**: `skills/_shared/assets/uc8-tla-bridge/`
- **進め方**:
  1. **モデル検査が必要な境界を自動検知する**: 数値比較などを含む `when` ガード付き `operation`（例: `d >= 1`）に `archsig verify --all-words` を実行すると、`guarded_operation_requires_model_check`（exit `2`）と `tla export` の案内が返ります（`Bool` や有限 enum のみのガードは TLC なしで直接判定します）。
  2. **TLA+ 仕様を自動導出する**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` で `.tla`・`.cfg`（既定でデッドロック検査有効、`--no-check-deadlock` で無効化可）・`tla-mapping.json` を生成します。
  3. **TLC の結果を ArchSig へ還流する**: TLC 実行後、`archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` で反例トレース（`refuted`）または有限境界内での通過結果（`established`、`proof_scope.bounded = true`）を `.archmap` に取り込みます。反例が返った場合は `archsig plan-obs --test-cases --from-tla <tla_handle> -H` でそのまま再現回帰テスト仕様（`TC-TLA-01`）へ変換できます。

## シナリオ 12: 結合制約の無回帰修復・3 枝高次 PR 合流・整数性不可能証明

- **こんな場面で**: API ゲートウェイ・認証・DB のタイムアウト連鎖のように、1 つの違反を局所修正すると別サービスの SLA 上限が壊れる結合制約を扱いたい。また、互いに素なファイルを変更して `git merge` も 2 本比較も通る 3 本以上の並行 PR の全体合流や、「有理数なら解けるが整数では絶対不可能」なシャード配置要求を証拠付きで切り分けたい。
- **サンプルアセット**: `skills/_shared/assets/uc11-coupled-borromean-repair/`
- **進め方**:
  1. **ナイーブな局所修正をコード編集前に阻止する**: `archsig verify --snapshot v1_bug --law-module TimeoutPolicy -H` で 2 件の複合違反（`deadline_budget`, `db_pool_band`）を確認したあと、直感的な局所案を `--why-not` で検査します。
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy \
       --why-not t1.auth_ms=210,t1.db_ms=40 -H
     ```
     `auth_sla_cap` 違反と `db_pool_band` 未解消の双方を短絡せず報告して阻止します（exit `1`）。
  2. **全制約同時成立の無回帰パッチを合成・検算する**:
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy -H
     archsig verify --on <h_sol>#0 --law-module TimeoutPolicy -H
     ```
     複数候補（`auth_ms=190, db_ms=60` / `195, 55` / `200, 50`）を返しつつ `verify --on` で無回帰を事前確認できます。
  3. **テキスト無競合な 3 枝高次（Borromean）PR 合流を検査する**: 3 本の独立 PR ハンドル（`h1#0`, `h2#0`, `h3#0`）について、2 枝合流は通過する一方、3 枝同時合流は全体予算超過で即座に阻止されます（共通ベース規約だけの部分合流は `--law-module` で切り分け可能）。
     ```sh
     archsig compose --merge <h1#0> <h2#0> --law-module PoolBudgetPolicy -H           # exit 0
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolBudgetPolicy -H   # exit 1 (merged_invariant_violated)
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolFloorsOnly -H     # exit 0 (共通下限のみ部分合流)
     ```
  4. **整数性ギャップの不可能性を証明する**: 奇数 5 シャードの 2 等分要求に対して `solve --diagnose --rational-relax` を実行すると、`verdict=refuted`（exit `1`）と素数冪局所障害（`mod 4` 非可解・SNF 合意）を厳密に返しつつ、参考有理解（`dp=-1/2, dr=1/2`）を分離表示します。
     ```sh
     archsig solve --change ShardPolicy.rebalance_shards --snapshot v1_bug \
       --law-module ShardPolicy --diagnose --rational-relax -H
     ```

## シナリオ 13: IaC・設定・アプリ越境の本番硬化監査と差分駆動 QA テスト圧縮

- **こんな場面で**: Terraform（`infra/storage.tf`）、Kubernetes YAML（`deploy/app.yaml`）、TypeScript アプリコード（`src/session.ts`）にまたがる本番セキュリティ硬化基準を 1 つの Law で継続監査し、必須要件と推奨・開発用デフォルト設定の差分分離、テスト観測の盲点抽出、PR 差分に絞った QA テスト圧縮、LLM 候補による静的解析事実の誤上書き防止まで自動化したい。
- **サンプルアセット**: `skills/_shared/assets/uc12-cross-domain-hardening/`（越境硬化・QA 圧縮）、`skills/_shared/assets/profile-production-hardening/`（必須／推奨分離スターター）
- **進め方**:
  1. **必須要件と推奨チェックを分けて本番硬化監査を実行する**: `uc12-cross-domain-hardening` で `archsig verify --snapshot v1_dev_defaults -H` を実行すると、3 ファイルそれぞれ（`infra/storage.tf`, `deploy/app.yaml`, `src/session.ts`）の本番硬化ギャップを 1-based 行範囲付きで同時報告します（硬化済み `v2_hardened` は exit `0`）。また、`profile-production-hardening` のように必須要件（`invariant required`）と推奨・フレームワーク開発用デフォルト設定の確認（`invariant optional`）を分けて定義しておくと、`archsig lock` でロックを生成したうえで `verify --include-optional --locked` を実行し、`required` 全成立時に exit `0` を維持したまま `optional` の違反・未観測を非ブロッキング `warning` として併記監査できます。
     ```sh
     archsig lock
     archsig verify --snapshot v_dev_defaults --include-optional --locked -H
     ```
     > 本番硬化プロファイルは上流 OSS のゼロデイ探索用 CVE ファザーの代替ではなく、自プロジェクトの本番セキュリティ／コンプライアンス基準とフレームワークの開発用デフォルト設定や仕様・解釈上の落とし穴（例: 文字列 `"false"` を真と評価する型変換の罠）との差分を継続監査する用途に適しています。
  2. **Law 駆動 QA テスト仕様と観測盲点を診断する**:
     ```sh
     archsig plan-obs --test-cases --snapshot v2_hardened -H
     archsig plan-obs --coverage --snapshot v2_hardened --expose HardeningLaw.session_surface -H
     ```
     `--coverage` は公開観測に含まれていないフィールドによる識別不能ペア（`fiber_unseparated`）と最小追加観測（`web_sess.cookie_samesite`, `web_sess.cors_wildcard`）を自動提案します。
  3. **PR 差分に関係するテスト仕様だけへ圧縮する**: スナップショット起点オリジンを変更頻度の低いマニフェスト（`config/manifest.yaml`）に置き、PR 差分では Unified Diff ハンク行粒度（`diff --impact --changed-diff -`）を使うことで、アンカー外ハンクの波及を防ぎつつ `src/session.ts` 編集時の `plan-obs --test-cases --from-diff` を関係するセッション系ルールのテストケース（11 件）だけに絞り込めます。
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     # ファイルパス指定も可能: archsig diff --impact --changed src/session.ts
     archsig plan-obs --test-cases --from-diff <h_dif> --snapshot v2_hardened -H
     ```
  4. **異なる取得手段による上書き防止で LLM 観測ゆらぎを遮断する**: `static_analysis` で確定したスロットへ異なる値の `llm_candidate` を上書きしようとすると exit `65`（`cross_origin_overwrite_blocked`）で自動遮断され、`--candidate` ＋ `archsig triage`（または複数観測者の `triage --compare` → `record --adopt`）による安全な競合解決へ誘導されます。
