# 第 5 章: 実践利用ケース集

この章では、日常的なルールチェックから大規模改修・外部ツール連携まで、実際の開発現場に即した 9 つの実践ケースを紹介します。もっとも基本的な「仕様やコーディング規約のチェック」から順に、現場の課題・AI エージェントへの依頼例・ArchSig の実行と結果の読み方を具体的に解説しています。

## ケース一覧（基本から応用へ）

| # | ユースケース | 現場でよくある題材 | 主に使うコマンド・問い |
| --- | --- | --- | --- |
| 1 | [【基本】仕様・コーディング規約・アーキテクチャルールをチェックする](#ケース-1-基本仕様コーディング規約アーキテクチャルールをチェックする) | 公開 API の認証必須、レイヤー依存禁止、設定値の上限チェック | `check`, `evaluate` |
| 2 | [コード全体を読み切らずに、仕様と実装の食い違いを段階的に検知する](#ケース-2-コード全体を読み切らずに仕様と実装の食い違いを段階的に検知する) | 請求・キャンセル処理の不変条件と不足観測・閉部分観測からの修復不能証明・反例操作列の特定 | `check`, `evaluate`, `needed`, `shigure_partial`, `shigure_safe_scheme`, `shigure_open_repair` |
| 3 | [仕様変更の前に「壊さず直せるか」と修正案を計算する](#ケース-3-仕様変更の前に壊さず直せるかと修正案を計算する) | 残高移動・割引率・状態遷移ガードの改修・将来要求の持ち上げ耐性 | `prepare`〜`apply`, `shigure_preservation`, `shigure_solve`, `shigure_interaction`, `shigure_safe_scheme`, `shigure_multi_lift` |
| 4 | [継続改修での鮮度チェック・影響範囲絞り込み・変更後再検証](#ケース-4-継続改修での鮮度チェック影響範囲絞り込み変更後再検証) | 共通ロジック改修後の差分確認・境界を保った内部置換の安全性確認 | `evidence --all`, `impact`, `reobserve`, `shigure_open_repair` |
| 5 | [静的解析ツール＋LLM 読解＋仕様書の食い違いを優先順位付けする](#ケース-5-静的解析ツールllm-読解仕様書の食い違いを優先順位付けする) | リトライ上限・公開 API 制約の不一致調査 | `static_analysis` + `Snapshot.candidates`, `shigure_multisource`, `reobserve` |
| 6 | [複数人・複数 AI の分担統合、複数 PR の合流、段階的な API 移行](#ケース-6-複数人複数-ai-の分担統合複数-pr-の合流段階的な-api-移行) | 注文・在庫・請求の同時改修、最小公開補完、3 本以上の並行変更統合、プロトコル v1→v2 移行 | `assemble`, `assemble_map`, `shigure_diagram`, `shigure_visibility`, `shigure_path`, `shigure_transfer`, `shigure_migration_plan`, `shigure_multi_lift` |
| 7 | [多言語・マイクロサービス横断のルール整合性を検証する](#ケース-7-多言語マイクロサービス横断のルール整合性を検証する) | Go API × TypeScript UI × Rust ワーカーの制約一致・分割観測下の内部置換整合 | 共通 Atom 定義, `check`, `shigure_occurrence`, `shigure_visibility`, `shigure_migration_plan`, `shigure_open_repair` |
| 8 | [並行処理・デッドロックを TLA+（TLC）と連携して設計案を絞る](#ケース-8-並行処理デッドロックを-tlatlcと連携して設計案を絞る) | 複数ワーカーによる在庫・枠の確保プロトコル比較 | `tla export`, TLC, `tla ingest`, `run` |
| 9 | [仕様が曖昧なレガシーコードで「次に確認すべき最小箇所」を絞る](#ケース-9-仕様が曖昧なレガシーコードで次に確認すべき最小箇所を絞る) | 解釈が割れる既存モジュールの調査コスト削減・有限入出力表からの最小線形実現復元と同型比較・整数複体の有限素数冪判定と零性反映 | `shigure_robustness`, `shigure_observations`, `shigure_hankel_realization`, `shigure_integer_obstruction`, `law-fibers` |

---

## ケース 1: 【基本】仕様・コーディング規約・アーキテクチャルールをチェックする

### 現場の課題（題材: 公開 API の認証必須・レイヤー依存禁止・設定値の上限チェック）
普段の開発で守りたい次のようなルールは、構文ベースの Linter だけでは書きづらく、コードレビューでの目視確認に頼りがちです。
- 公開 API のハンドラはすべて認証チェックを通ること
- ドメイン層からインフラ層へ直接依存しないこと
- 外部連携クライアントのタイムアウト値は既定の上限以下であること

ArchSig のもっとも基本的な使い方は、こうした仕様・コーディング規約・アーキテクチャルールをそのまま Law として宣言し、コードから観測した事実（ArchMap）に対して一括チェックすることです。

### AI エージェントへの依頼例（同梱 SKILL 経路）
```text
<bundle>/skills/archsig-observe/SKILL.md に従って、
src/api/ と src/domain/ がチームの規約を守っているかチェックしてください。

1. 現状の実装: src/api/ の公開エンドポイントと src/domain/ 配下のモジュール
2. 保存するルール（Law）:
   - 公開エンドポイントはすべて認証チェックを通ること
   - ドメイン層のモジュールはインフラ層を直接 import しないこと
3. 許容変更: なし（現状のチェックのみ）
4. 目的条件: 規約違反があれば該当するエンドポイント・モジュールとソース位置を一覧してほしい
```

### Law と実行コマンドのイメージ
Law は次のようにシンプルに書けます（`when` の条件を満たす対象すべてを検査します）。

```text
law "archsig.law/2" semantics "archsig/0.6.0";

reading ApiConventions {
  use vocabulary ApiModel version "1" digest "sha256:...";

  law required authRequiredOnPublicApi(ep: Endpoint) when ep.isPublic:
    ep.checksAuth;

  law required noInfraDependencyInDomain(m: Module) when m.isDomainLayer:
    not m.importsInfra;
}
```

パラメータを束縛せずに `check` を実行すると、snapshot 内のすべての `Endpoint`・`Module` をまとめて検査します。

```sh
"$cli" run \
  --project "$work/project.json" \
  --ask 'auth=check(ApiConventions.authRequiredOnPublicApi)' \
  --ask 'layer=check(ApiConventions.noInfraDependencyInDomain)' \
  --format human
```

### 結果の読み方と実コードへの戻し方
- **全件違反なし（`established`, exit `0`）**: 観測した全エンドポイント・全モジュールが規約を満たしています（なお、パラメータ未束縛の `check` では全体 `applicability` が `"applicable"` となり、前提が一度も当てはまらなかった場合も空族として `established` になります。実際に検査対象が含まれていたかを確認するには、`instances[]` 内の各行の `applicability`（個別対象で前提不成立なら `"not_applicable"`）や `checked` 件数、または `bind.ep=...` の個別指定で確認します）。
- **違反あり（`refuted`, exit `1`）**: 違反した具体的な対象（例: `ep = @v1/export_csv`）と、その根拠となったソースファイル・UTF-8 バイト範囲が返ります。該当コードを開いて認証チェック漏れや不正な依存を修正し、再観測して `established` になったことを確認します。
- まずはこの `check`（および値の確認に `evaluate`）だけで始めるのが、ArchSig を現場へ導入する一番手軽な一歩です。

---

## ケース 2: コード全体を読み切らずに、仕様と実装の食い違いを段階的に検知する

### 現場の課題（題材: 請求・キャンセル処理）
決済サービスの請求モジュールで、「キャンセル済みの請求に対して再課金や金額更新が走らないこと」「請求の合計金額が常に 0 以上であること」を確かめたいとします。ドキュメントは古く、単体テストも全分岐を網羅していません。コード全体を最初から隅々まで読むとコストがかさむうえ、AI に丸投げすると見落としや思い込みが混ざります。

### AI エージェントへの依頼例（同梱 SKILL 経路）
```text
<bundle>/skills/archsig-observe/SKILL.md に従って検証してください。
1. 現状の実装: services/billing/ の請求確定・キャンセル・返金の操作と状態更新
2. 保存するルール（Law）:
   - キャンセル済み請求は更新処理へ到達しないこと（必須）
   - 割引適用後の合計金額が負にならないこと（必須）
   - 拒否経路が例外ではなく正常リターンで終わるか（仮説として確認）
3. 許容変更: 今回は現状の検証のみ（変更なし）
4. 目的条件: ルール違反があれば反例とソース位置を出し、未確認項目があれば次に読む箇所を特定してほしい
```

### ArchSig の動きとコマンド例
エージェントは必須要件を `law required`、未確定の仮説を `law optional` として Law に書き、まず把握できた範囲だけを ArchMap に記録して実行します。

```sh
"$cli" run \
  --project "$work/project.json" \
  --ask 'val=evaluate(Billing.netAmount,bind.s=@v1/inv_cancel)' \
  --ask 'ok_guard=check(Billing.noUpdateAfterCancel,bind.s=@v1/inv_cancel)' \
  --ask 'ok_nonneg=check(Billing.nonNegativeTotal,bind.s=@v1/inv_cancel)' \
  --ask 'need=needed($ok_nonneg)' \
  --format human
```

### 結果の読み方と実コードへの戻し方
- **`undetermined`（exit `2`）が出たとき**: `needed($ok_nonneg)` が「`inv_cancel` の `discountCap` フィールドが未観測」といった具体的な `(snapshot, subject, field)` を返します。エージェントはその該当箇所だけをソースから追加読解し、ArchMap に足して再実行します（関係ないファイルまで無闇に読み広げません）。
- **`refuted`（exit `1`）が出たとき**: 反例となった経路・値と、根拠となるファイルの SHA-256・UTF-8 バイト範囲が返ります。「例外ハンドラ経由で更新処理へ抜けるパス」などの不具合箇所を直接開いて確認できます。
- **部分観測のまま矛盾を見つけたいとき**: 未確認項目が残る段階でも、`shigure_partial` を使えば三値論理（強 Kleene）で確定できる範囲を評価でき、既存観測どうしが矛盾している場合は極小不整合部分集合（MUS）から原因の記録を特定できます。
- **任意回数の連続操作でも不変条件が保たれる初期状態を切り分けたいとき**: 状態更新が分岐ガードを持たない多項式変換として表せる範囲では、`shigure_safe_scheme` を使うと、初期状態から任意長の操作語を実行しても破綻しない最大安全状態集合と安定語長 $m_0$ を求め、破綻する初期状態には最短の反例操作語を特定できます。
- **見えていない外部コードを一切読まずに「この閉じた部分観測だけでは修復不能」と証明したいとき**: 既に読んだ部分（閉被覆セル・境界固定面）と環境側の許容変更範囲を指定して `shigure_open_repair` を実行すると、双対汎関数による外部非依存の修復不能証拠（および必要なら環境全体の補完でも防げない反例）を構成でき、読解対象外のコードを追加調査する前段で不可能性を確定できます。

---

## ケース 3: 仕様変更の前に「壊さず直せるか」と修正案を計算する

### 現場の課題（題材: 台帳の残高移動・手数料調整）
会計・台帳モジュールに新しい調整処理を追加したいとします。「借方と貸方の合計が常に 0（保存則）」などの既存ルールを保ったまま、許されたパラメータ範囲だけで新しい要件を満たせるかを、実装に入る前に確認したい場面です。

### AI エージェントへの依頼例（同梱 SKILL 経路）
```text
<bundle>/skills/archsig-observe/SKILL.md に従って変更可能性を調べてください。
1. 現状の実装: services/ledger/ の残高（balance）と引当（reserve）の更新処理
2. 保存するルール（Law）: balance + reserve = 0 を全操作の前後で保つこと
3. 許容変更: balance と reserve の増減パラメータ d の調整のみ許可（保存ルール自体は固定）
4. 目的条件: ルールを保ったまま変更できる最小範囲と具体的な修正パラメータを求めたい。解がない場合はどの制約が衝突しているか示してほしい
```

### パターン A: 段階的な修復計画ループ（最小変更範囲と候補の選択）
「どの変数を変えれば直せるか」「どの追加観測が要るか」を段階的に絞り込みたいときは、修復ループを 1 回の `run` でつなぎます。

```sh
"$cli" run \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation.json" \
  --ask 'p=prepare(Rule.Target,using=Rule.Adjust,on=@v1/root)' \
  --ask 'r=scopes($p.problem)' \
  --ask 's=solve($p.problem,within=$r.ranges[0],mode=solutions)' \
  --ask 'c=candidate($s.solutions,index=0)' \
  --ask 'a=apply($c.assignment,in=$s.solutions)' \
  --ask 'recheck=check(Rule.Target,on=$a.object)' \
  --out "$work/repair-loop"
```

- 修復の可否判定だけなら `observe(..., output=decision)`、具体的な採用値まで決めるなら `observe(..., output=assignment)` を挟むことで、追加観測すべき箇所を最小化できます。
- 同梱スクリプト `sh "$skill/scripts/run-common-loop.sh" "$cli" "$work/finite" finite missing` で有限・整数の最小ループ例をすぐ試せます。

### パターン B: SHIGURE による修正パラメータの直接求解
多項式・アフィン領域の保存条件であれば、`shigure_preservation` / `shigure_solve` / `shigure_interaction` を使って条件付き解空間を直接計算できます（通常の `reading` からの自動変換に対応）。

```sh
"$cli" run \
  --project "$skill/assets/cli-workflow/project.json" \
  --ask 'pres=shigure_preservation(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --ask 'sol=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --format human \
  --out "$work/shigure-solve"
```

### 結果の読み方と人間の判断
- **解が存在するとき（`established`）**: 復元されたパラメータとモデル上の検算結果（`reevaluation.scope: "mathematical_model_reevaluation"`）を確認します。複数の有効な解や変更範囲がある場合は、実装コストや保守性を踏まえて人間が採用案を選びます（判断ポイント 4）。
- **解がないとき（`refuted`）**: 解なしの検算証拠（`empty_witness`）または相互作用解析（`shigure_interaction`）から「どの制約群が同時に成り立たないか」が返ります。仕様要件や許容変更範囲のどちらを見直すかを人間が判断します（判断ポイント 3）。
- **非一意の読み違いに注意**: 基本の `repair` が `refuted` でも `existence == established` のときは「解が複数ある（一意でない）」状態です。修復不能ではないため、パターン A の `prepare` → `solve` → `candidate` → `apply` を使って候補を選びます。
  - 実務上「許される変更範囲（エッジ凍結）」と「追加観測コスト」のバランスを取りたい場合は、`shigure_repair_obs` を使うと、凍結範囲ごとの三項保存則・整数アフィン制約の剰余障害分離・上書き置換と許可範囲×観測費用のパレート極小解一覧（非凸含む）を合わせて計算できます。
  - 改修後の操作族が初期値を起点に**何手先でも不変条件を保ち続けるか**（有限段ではなく全語不変性）を確認したい場合は、`shigure safe_scheme` を定義して `shigure_safe_scheme` を実行します。イデアル昇鎖の収束から安定語長 `stabilizing_word_length`（$m_0$）と全語閉包恒等式、非被約表現や 1 次微小摂動（双対数プローブ）を含む初期状態ごとの安全判定が得られます。
  - また、その改修候補が**将来の要求拡張に対しても内部調整だけで追従できるか**、あるいはルール追加時に接方向が失われないかを事前に診断したい場合は、`shigure multi_lift`（`future_req` ブロック）を定義して `shigure_multi_lift` を実行します。1 次持ち上げ障害、滑らかな局所チャートの有無（Fitting 小行列式判定）、および表示変更前後の接空間の保存有無を同時に確認できます。
- **実コードへの戻し方**: 採用した解を実コードへ反映したあと、必ずビルド・テストとケース 4 の再検証（`reobserve`）を行います。

---

## ケース 4: 継続改修での鮮度チェック・影響範囲絞り込み・変更後再検証

### 現場の課題（題材: 共通の料金計算・認証ロジック改修後の確認）
継続開発しているリポジトリで、ある PR が共通モジュールを書き換えました。以前作成した ArchMap や検証結果のどこが古くなったのかを把握し、無関係なモジュールまで全部やり直さずに「影響があるルールだけ」を再観測・再検証したい場面です。

### 実行の流れ
```sh
# 1. リポジトリ全体でファイル SHA-256 と UTF-8 バイト範囲の鮮度を一括チェック
"$cli" evidence \
  --archmap "$work/observation-v1.json" \
  --root "/path/to/target-repo" \
  --all \
  --jobs 4 \
  --format human

# 2. 古くなった観測から、再確認が必要なルール・問いの影響範囲（invalidation_cone）を算出
"$cli" impact \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-v1.json" \
  --root "/path/to/target-repo" \
  --ask-file "$work/queries.asks" \
  --format human

# 3. 影響範囲のコードだけを再観測して新 snapshot（observation-v2.json）を作成し、前後を一括比較
"$cli" reobserve \
  --before-archmap "$work/observation-v1.json" \
  --before-ask-file "$work/queries.asks" \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-v2.json" \
  --ask-file "$work/queries.asks" \
  --format human \
  --out "$work/reobserve-1"
```

### 結果の読み方と実務上のメリット
- **鮮度ずれの機械検知（`evidence --all`）**: 実ファイルが 1 バイトでも変わっていれば `stale_atoms` に一覧化され、exit `1` で通知されます（古い観測結果を現状と誤認する事故を防げます）。
- **制約経由の影響範囲特定（`impact`）**: 変更されたフィールド `x` が直接書かれていないルールでも、`x = y` のような制約経由で `y` の判定が変わりうる場合は `affected` に分類されます。影響外の `unaffected` は再読解を省けます。
- **変更前後の明確な対比（`reobserve`）**: 旧 snapshot を上書きせず新 revision の別 snapshot として比べるため、「以前 `refuted` だったルールが `established` へ直ったか」「別のルールが新たに `refuted` へ退行していないか」を `shigure.transitions` と `shigure.delta_slots` で一目確認できます。
- **内部実装の差し替えが境界外の呼び出し元を壊さないか確かめたいとき**: モジュール内部を変更して境界条件を固定したい継続改修では、`shigure_open_repair` を使うと共有関係の保存（`before` と `after` の共有関係の一致）と境界固定（境界変数の意図しない漏洩や環境整合反例の有無）に加えて、モデル細分化（`subdivision`）や厳密同型（`strict_iso`）の下でも置換安全性の結論が保たれるかを検査できます。

---

## ケース 5: 静的解析ツール＋LLM 読解＋仕様書の食い違いを優先順位付けする

### 現場の課題（題材: リトライ上限・タイムアウト設定の食い違い調査）
あるサービスのリトライ設定について、次の 3 つの情報源が食い違っているとします。
- **コンパイラ／静的解析ツール**が抽出したコード上の定数値: `configured_retries = 3`
- **仕様書**の記載: `spec_retries = 5`
- **LLM 読解**が呼び出し元ラッパーから推定した実効上限: `effective_limit = 5`（仮説）

従来の AI レビューでは、AI が自分の判断で片方の値に丸めてしまい、本当の食い違いが隠れがちです。ArchSig では各情報源を区別したまま保持し、矛盾と確認優先順位を機械的に計算します。

### 情報源ごとの記録ルール

| 情報源 | `Origin.mode` | `Origin.kind` | ArchMap での扱い |
| --- | --- | --- | --- |
| 既存静的解析ツール（`cargo clippy`, `go vet`, `tsc`, `ruff` 等） | `observed` | `static_analysis` | 確定事実 `atoms[]`（競合する座標は `candidates[]` にも併存可） |
| LLM 読解（仕様意図・使用文脈の仮説） | `proposed` | `llm_candidate` | 未検証候補 `Snapshot.candidates[]`（確認前に確定事実へ昇格させない） |
| 仕様書・設計・コーディング規約 | `specification` | `human_adopted` | Law の根拠、または比較用の候補・snapshot |
| 人間が実コードで確認確定した事実 | `observed` | `human_adopted` | 新 snapshot の確定事実 `atoms[]` |

> **禁止事項**: 静的解析ツールの警告テキストや「違反ありフラグ（`has_warning = true`）」をそのまま Atom 値にしてはいけません。定数値・可視性・呼び出し回数などの**原始事実**だけを ArchMap に記録し、適合判定は Law 側で行います。

### 実行例（同梱アセット `skills/archsig-observe/assets/static-analysis-intake/`）
```sh
intake="$skill/assets/static-analysis-intake"

# 1. 複数情報源の競合候補を --root 付きで優先度付け（1-based 行範囲付き）
"$cli" run \
  --atom-definition "$intake/intake.atoms.json" \
  --law "$intake/intake.law" \
  --archmap "$intake/intake.archmap.json" \
  --root "$intake" \
  --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
  --format human

# 2. 実コードを確認して確定値を新 snapshot へ記録したあと、競合解消を reobserve で確認
"$cli" reobserve \
  --before-archmap "$intake/intake.archmap.json" \
  --before-ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
  --atom-definition "$intake/intake.atoms.json" \
  --law "$intake/intake.law" \
  --archmap "$intake/intake-resolved.archmap.json" \
  --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v2_resolved,bind.RetryPolicy=@v2_resolved/policy1)' \
  --format human
```

### 結果の読み方と実コードへの戻し方
- **高次矛盾の見落とし防止**: 2 つの情報源同士では整合していても、3 つ以上を合わせると矛盾するケースを `minimal_conflict_sets` に全件列挙します。
- **確認順序の自動化**: `--root` を付けると、`multisource.triage_items[]` が優先度順（`high_llm_candidate` → `medium_conflict` → `low_unverified`）かつ実ファイルの 1-based 行範囲（`line_start` / `line_end`）付きで返ります。まず `high_llm_candidate` の行を人間が開いて実コードを確認し、誤っていた仮説を却下して新 snapshot に確定記録します（判断ポイント 2）。

---

## ケース 6: 複数人・複数 AI の分担統合、複数 PR の合流、段階的な API 移行

### 現場の課題（題材: 注文・在庫・請求の同時改修とプロトコル v1 → v2 移行）
大規模な改修では、次のような「局所では正しいのに全体で壊れる」問題が頻発します。
- **担当分担のズレ**: 注文チーム・在庫チーム・請求チーム（または複数 AI エージェント）がそれぞれ自分のモジュールを直し、単体ではルールを満たしているのに、共有する取引 ID や状態対応が全体で噛み合わない。
- **並行 PR の衝突**: 同じベースから分岐した PR-A（課金ロジック変更）と PR-B（割引ロジック変更）を両方マージしても整合するか事前に知りたい。
- **段階移行の破綻**: API やデータ形式を旧版（v1）から新版（v2）へ一括切替できず、中間版（v1.5）を挟む必要があるが、旧クライアントの操作が移行途中で壊れないか確認したい。

### シナリオ別の使い分け

| やりたいこと | 使う問い・コマンド | 実務での活用イメージ |
| --- | --- | --- |
| **担当別モデルの全体組立て** | `assemble`, `assemble_map`, `reobserve --alignment` | 各担当の局所モデルと共有インターフェース対から全体対象（`object`）を組み立て、**組立て後の全体に対して元 Law を検査**します。改修後も `reobserve --alignment` で「前回選んだ候補がまだ有効か（`retained` / `excluded`）」を追跡できます。 |
| **並行 PR・分岐変更の合流検証** | `shigure_diagram` | 分岐した 2 つ以上の変更（PR-A / PR-B）が合流できる統合パラメータと可換残差を計算し、合流後の全頂点・全辺を復元・検算します。 |
| **段階移行の経路探索** | `shigure_path` | 許可された変更ステップの組合せで、旧プロトコルから新プロトコルへ到達できる移行経路（中間ステップ列）を探索し、違反するステップを診断します。 |
| **状態移行と旧操作の保存** | `shigure_transfer` | 旧版の有効状態を新版へ移行する写像（リフト）が存在するか、共通操作や旧版の操作語が多段移行を経ても保存されるかを検証します。 |
| **最小公開インターフェース補完** | `shigure_visibility` | 各担当の変更範囲全体で局所判定が可能か、また公開項目（例: 合計値 `x + y`）だけを突き合わせる照合で見かけ上通る偽一致（`(0, 0)` と `(1, -1)` 等）が起きないかを検査し、不足時に過不足ない包含極小・費用最小の追加公開セットを算出します。 |
| **同時変更幅・一時接続・費用最適化** | `shigure_migration_plan` | 依存頂点を段階的に移行する際の最小橋集合（一時接続資源）と段階配置の最適化、状態グラフ上の零費用閉路を含む最短遷移部分グラフ、木分解 min-plus DP による比較 groupoid 復元を行います。 |
| **3 本以上の並行変更混合・非可換重なり補正・将来要求耐性** | `shigure_multi_lift` | 標数 $2, 3$ でも割り算なしで 2 変更混合・3 重持ち上げ障害（2 変更補正の誘導自由度調整を含む）を厳密検算し、有限自己同型群の重なり貼り合わせ補正可否や将来要求の持ち上げ可能性・滑らかチャートを診断します。 |

- 分担モデルの組立て例は、同梱スクリプト `sh "$skill/scripts/run-common-loop.sh" "$cli" "$work/assembled" assembly observed` で動作を確認できます。

---

## ケース 7: 多言語・マイクロサービス横断のルール整合性を検証する

### 現場の課題（題材: Go API ゲートウェイ × TypeScript フロントエンド × Rust 課金ワーカー）
複数言語で構成されたシステムでは、Go のコンパイラ、TypeScript の `tsc`、Rust の `cargo check` はそれぞれのリポジトリ内でしか効きません。その結果、「API が返すステータス列挙」「UI が送信する金額単位（円 vs セント）」「ワーカーが想定するリトライ上限」といった**サービスをまたぐ前提のズレ**が本番障害につながります。

### どう使うか
ArchSig の計算核はプログラミング言語に依存しないため、サービス横断の共通語彙を 1 つの **Atom 定義** にまとめ、各サービスから観測した事実を同じ **ArchMap**（または `correspondence` で結んだ構造）へ集約して検証します。

1. **共通スキーマ（Atom 定義）を定義する**: たとえば `OrderStatus`、`MoneyUnit`、`RetryBudget` といった業務概念を言語非依存のフィールドとして定義します。
2. **各サービスから原始事実を集める**: Go 側は `go list` / `go vet`、TypeScript 側は `tsc`、Rust 側は `cargo clippy` など各言語の静的解析ツール（`static_analysis`）と LLM 読解（`llm_candidate`）を使い、ソースの SHA-256 と UTF-8 バイト範囲付きで ArchMap へ記録します。
3. **横断ルールを Law で検証する**: 「ゲートウェイの許可上限 ≦ ワーカーの処理上限」「UI と API の通貨単位・状態コードが対応写像（`correspondence`）を保つ」などを `check` / `map` で検証します。
4. **別名・値変換・公開インターフェースの不足と内部置換安全性を切り分ける**: サービス間で名前だけ異なる同一概念（別名）と、単位変換やエンコードを挟む別概念が混ざりやすい箇所では、`shigure_occurrence` を使って使用文脈に基づく同値性・分離条件を確認し、複数サービスが共有フィールドの一部や集約値だけを公開していて局所的には成立するのに統合時に破綻する偽一致の危険がある箇所では `shigure_visibility` で過不足ない最小追加公開セットを求めます。またサービス境界を一括切替せず同時変更幅や一時アダプタ（橋接続）の上限内で移行する場合は `shigure_migration_plan` で段階配置と最小一時接続数を計画し、既存インターフェースの境界条件を固定したまま特定サービスの内部ロジックだけを置き換える際には `shigure_open_repair` で共有関係の保存・境界固定・部分観測のみでの修復不能性を検証できます。

```text
Go API (go vet + LLM)      ──┐
TS Frontend (tsc + LLM)    ──┼──> 共通 Atom 定義 ＋ 横断 ArchMap ＋ 横断 Law
Rust Worker (clippy + LLM) ──┘           │
                                         ▼
                           archsig check / run (言語非依存の整合判定)
```

---

## ケース 8: 並行処理・デッドロックを TLA+（TLC）と連携して設計案を絞る

### 現場の課題（題材: 複数ワーカーによる在庫・枠の確保プロトコル）
1 枠しかない在庫に対して 2 つのワーカーが同時に確保（claim）を行う処理で、「案 A（読み取りと更新を分けた非アトミック実装）」と「案 B（アトミック更新）」を比較したいとします。静的構造だけでは複数ワーカーの実行順序（インターリービング）による二重確保（`claimed > capacity`）やデッドロックを検知できません。

> TLA+ / Java / TLC が未導入の環境でも ArchSig 単体は完結します。`tla export` / `tla ingest` 自体も Java なしで動作します。

### 実行の流れ（同梱アセット `skills/archsig-observe/assets/tla-bridge/`）
```sh
tla_sample="$skill/assets/tla-bridge"

# 1. ArchSig モデルから TLA+ 仕様（.tla / .cfg）と対応表（tla-mapping.json）を導出
#    整数（Z）型の状態フィールドと change パラメータには必ず --bound / --param で有限境界を明示する
"$cli" tla export \
  --atom-definition "$tla_sample/claim.atoms.json" \
  --law "$tla_sample/claim.law" \
  --archmap "$tla_sample/claim.archmap.json" \
  --reading ClaimNonAtomic \
  --snapshot cand_a \
  --subject state_a \
  --module ClaimNonAtomic \
  --bound w1_phase=0..2 \
  --bound w2_phase=0..2 \
  --bound claimed=0..2 \
  --bound capacity=1..1 \
  --check-deadlock true \
  --out "$work/tla-cand-a" \
  --create-parents --overwrite

# 2. Java + tla2tools.jar がある環境で TLC を実行し、ログを保存
# java -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC \
#   -workers 1 -config "$work/tla-cand-a/ClaimNonAtomic.cfg" \
#   "$work/tla-cand-a/ClaimNonAtomic.tla" > "$work/tla-cand-a/tlc.log" 2>&1 || true

# 3. TLC ログを --root 配下へ配置し、根拠付きで ArchMap へ還流（サンプルには同梱ログ tlc-cand-a.log を用意）
cp "$tla_sample/tlc-cand-a.log" "$work/tla-cand-a/tlc.log"
"$cli" tla ingest \
  --mapping "$work/tla-cand-a/tla-mapping.json" \
  --tlc-log "$work/tla-cand-a/tlc.log" \
  --archmap "$tla_sample/claim.archmap.json" \
  --root "$work" \
  --snapshot-id tla_cand_a \
  --record-entity ClaimModel.TlaCheckRecord \
  --record-subject rec_cand_a \
  --out "$work/claim-after-tla.archmap.json" \
  --create-parents --overwrite

# 4. 還流した反例最終状態と探索メトリクスを ArchSig 上の Law で評価
"$cli" run \
  --atom-definition "$tla_sample/claim.atoms.json" \
  --law "$tla_sample/claim.law" \
  --archmap "$work/claim-after-tla.archmap.json" \
  --ask 'ce=check(ClaimNonAtomic.withinCapacity,bind.s=@tla_cand_a/state_a_ce)' \
  --ask 'sel=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_a/rec_cand_a)' \
  --ask 'unbounded=check(ClaimSelection.unboundedDomainExhausted,bind.r=@tla_cand_a/rec_cand_a)' \
  --format human
```

### 結果の読み方と設計案の絞り込み
- **案 A（反例検出: `verdict: "counterexample_found"`）**: TLC が見つけた二重確保の最終状態が `<subject>_ce` に生値で書き戻され、元の Law（`withinCapacity`）に対する `check` が ArchSig 自身の計算として `refuted` を返します。これにより案 A を根拠付きで却下できます。
- **境界超過（`bound_exceeded`）とデッドロック（`deadlock_found`）の区別**: `TypeOK` 違反は Law の不変条件違反とは別に `type_ok_violated` として記録されるため、「`--bound` を広げて再検証すべきか」「プロトコル自体を直すべきか」を明確に判断できます。
- **案 B（有限モデル通過）での過大一般化防止**: 有限境界で通過しても（`bounded_variable_count > 0`）、`unboundedDomainExhausted` は `refuted` となり、「指定した有限境界と仮定の下での通過」と「無条件の一般証明」を取り違えない仕組みになっています。
- **TLA+（TLC）と `shigure_safe_scheme` の使い分け**:
  - 並行インターリービング、デッドロック、条件分岐（ガード）付き遷移を有限境界付きで探索する場合は **TLA+（`tla export` / TLC / `tla ingest`）** を使います。
  - ガード分岐を持たない全域多項式操作族に対して、状態遷移の**操作語長に上限を置かず**任意の反復後にわたり不変条件が保たれるか（安定語長 $m_0$ と最大安全状態集合）を代数的閉包恒等式で証明したい場合は **`shigure_safe_scheme`** を使います（逆に `shigure_safe_scheme` でガード付き操作を指定すると `applicability_condition_not_met` として TLA+ などの分岐対応手法への切り分けを促します）。

---

## ケース 9: 仕様が曖昧なレガシーコードで「次に確認すべき最小箇所」を絞る

### 現場の課題（題材: ドキュメントのない巨大レガシーモジュールの改修調査）
長年運用されたレガシーモジュールを改修するとき、コードの読み方によって複数の解釈が成り立つことがあります（例: あるフラグが「課税対象か」「非課税例外か」が呼び出し元の外部設定次第で変わる）。推測で 1 つに決め打ちすると事故になり、かといって関連コード 50 ファイルを全部精査する時間もない場面です。

### どう使うか
1. **複数解釈を潰さずに候補族として保持する**: 観測と整合する解釈を 1 つに絞り込まず、`shigure family` として定義します。
2. **どの解釈でも安全な案があるか調べる（`shigure_robustness`）**: 全解釈のもとでルールが成立する変更案（頑健な案）があれば、追加調査なしで安全に進められます。
3. **解釈によって結論が割れるとき、最小の追加確認項目を求める（`shigure_observations` / `shigure_repair_obs`）**: どの解釈が正しいかで成否が分かれる場合、結論を確定するために確認すべき**最小かつ最小費用の観測項目セット**を算出します。前の問いの返答に応じて次の問いを選ぶことで最悪費用を静的監視より削減できる場合には、`shigure_repair_obs`（`adaptive`／`from_observations`）で適応的決定木を構築できます。人間やエージェントは、その数箇所だけを実コードや担当者へ確認すれば結論が確定します（判断ポイント 2）。
4. **観測粒度の十分性を手早く点検する（`law-fibers`）**: 有限のケース一覧について「今見ている観測項目だけでルール判定の差を見分けきれているか（同じ観測値なのに判定が割れる反例がないか）」を調べたいときは、`archsig law-fibers --table table.json` を補助的に使えます。
5. **有限長までの入出力表から最小状態実現を復元・比較する（`shigure_hankel_realization`）**: ブラックボックスに近いレガシーモジュールの状態遷移について、語長 $2N-1$ までの有限入出力表から最小線形実現の入力・出力・演算行列を復元したいときや、旧実装と新実装の 2 つの最小実現が有限語長 $2N-1$ の範囲で同型かどうか（異なる場合は両者を分離する最短の操作列 `shortest_separating_word`、整数係数域での余核 torsion を含む到達性・可観測性の判定）を確認したいときに使えます。
6. **整数複体の局所修復可否・比較写像の単射性・離散調和下界を判定する（`shigure_integer_obstruction`）**: 有理数上では修復できる変更や問題が整数係数では解けないときに、必要な有限個の素数冪 $\mathbb{Z}/p^\alpha\mathbb{Z}$ 上の局所チェックと CRT による整数修復判定を分離して調べたいときや、比較写像で零に見える異常が元側の真の障害を隠していないか（写像錐カーネルによる反証要素抽出）、離散 Hodge–Laplacian スペクトル積と双対周期下界を確認したいときに使えます。

---

前章: [第 4 章: 入出力の仕組みと読み方](04-inputs-and-outputs.md) | [目次](README.md) | 次章: [第 6 章: CLI コマンド・問いリファレンス](06-cli-and-queries.md)
