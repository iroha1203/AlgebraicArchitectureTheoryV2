# n1024: リリース版 ArchSig v0.6.0 による 6 大 OSS 横断実測と SHIGURE v2 / ArchSig v0.7.0 への洞察

> **理論とツールの次の一手は、机上の理想化モデルではなく、実在のコードベースにリリース版バイナリをぶつけたときに生じる「摩擦・盲点・想定外の成功と破綻」から最も鋭く導かれる。**
> **本ノートは、公式リリース版 [ArchSig v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0) と同梱 SKILL 群を用い、4 言語・6 領域の実在 OSS（Medusa, OpenFGA, RQ, Axum, Hono, HashiCorp Raft）に対して計 200 回超の CLI 実測を行った記録と、そこから得られた 10 の横断的洞察、および [n1023（SHIGURE v2 & ArchSig v0.7.0 構想ノート）](n1023_shigure_v2_and_archsig_v0_7_0_design.md)への設計反映指針をまとめたものである。**

---

## 1. なぜ今、リリース版 v0.6.0 による多領域 OSS 横断実測が必要だったか

[n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) では、SHIGURE 論文（[arXiv:2612.22869](https://arxiv.org/abs/2612.22869)）の到達点から数学をボトムアップに拡張し、AI 駆動開発（バイブコーディング・並列エージェントスウォーム・大規模基幹系）の現場課題からトップダウンに **SHIGURE v2** と **ArchSig v0.7.0** の青写真を描いた。

しかし、これまでの実証には明確な空白が残っていた。

1. **[n1018（実践検証の振り返り）](n1018_archsig_practical_validation_retrospective.md)は v0.6.0 以前（旧入力形式・統一 DSL 導入前）の記録**であり、統一 DSL（`*.atoms` / `*.law` / `*.archmap`）、現行 16 コマンド体系、SHIGURE エンジンの全機能（アリアドネ局所消去、複数情報源トリアージ、追加観測計画、複数 PR マージ、段階移行、TLA+ 連携）、および 6 種の同梱 SKILL 群を通した実測ではなかった。
2. **SHIGURE 論文の実在 OSS 検証は Geth（Go 言語・EIP-4895 出金残高加算）の深掘りに集中**しており、TypeScript・Python・Rust を含む多様な言語、非算術の認可・グラフ関係、非同期ワーカーと不等式ガード、実 Git コミット履歴の連続追従、AI の報酬ハッキング（ごまかし修正）、3〜4 並列 PR マージを横断した実測がなかった。

そこで本実験では、GitHub Release `v0.6.0` の公式配布物をそのまま展開し、性質の異なる 6 つの著名 OSS に対して同梱 SKILL の手順どおりにモデリング・検証・修復・履歴追従・並列統合・スケーリング計測を実施した。

### 1.1 測定環境と対象バイナリの固定

- **配布アーカイブ**: `archsig-v0.6.0-macos-universal.tar.gz`（GitHub Release `v0.6.0` 公式配布物）
  - アーカイブ SHA-256: `45129469169b66353e6350f3549d0a799954ad6740fc6b256f6f1bb779787f75`（`SHA256SUMS.txt` と完全一致）
  - 実行バイナリ `bin/archsig` SHA-256: `cec43364aed52e8d23b2bdfa32ea8d4d9ac25c2a3e2b980368345b62c0ea1538`
  - バージョン出力: `version: "0.6.0"`, `format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`（同梱 `verify-assets.sh` 全 31 ケース合格）
- **実行ホスト**: macOS 27.2.1 (`BuildVersion 26B131`), Apple Silicon `arm64`（ネットワーク遮断の標準サンドボックス内で実行時間と `/usr/bin/time -l` による最大 RSS・実行命令数を計測）

### 1.2 対象とした 6 大 OSS と検証マトリクス

| 実験 ID | 対象 OSS（言語・固定 commit） | 領域・コード構造の特徴 | 主に検証した v0.6.0 機能・同梱 SKILL と意地悪な負荷条件 |
| --- | --- | --- | --- |
| **Exp 1** | **`medusajs/medusa`**<br>TypeScript (`f33ce364`) | EC カート・割引配分・税・決済（20桁 `BigNumber` と最小通貨単位 `Math.round` の混在） | `archsig-spec-check` / `design-explore`、`Z` vs `Q` の 1 セント丸め障害、`--diagnose --rational-relax`、`--future-req`、順序非可換性、**AI のごまかし修正 4 類型に対する耐性監査** |
| **Exp 2** | **`openfga/openfga`**<br>Go (`aba82634`) | ReBAC 認可エンジン・マルチテナント分離・キャッシュ階層（算術ゼロの純粋記号・集合・写像構造） | `archsig-help` / `observe`、非算術 DSL 表現限界、**複数 LLM 読解の競合（`triage`）と粒度不一致（1 対象 vs 2 対象分割）**、**「単独では安全、合わせると漏れる」複数情報源の推論漏洩** |
| **Exp 3** | **`rq/rq`**<br>Python (`b1762548`) | 非同期ジョブキュー・ワーカー `fork`/`setpgrp`・心拍リース・リトライカウンタ（`12,364` 行） | 部分観測からの追加観測計画（`plan-obs --from` / `--interpretation --adaptive`）、**不等式ガード `retries_left > 0` の壁**、**`tla export` / `ingest` の 12 障壁とモデル二重管理コスト** |
| **Exp 4** | **`tokio-rs/axum`**<br>Rust (`14122eab` → `b04b2988`) | マルチクレート Web フレームワーク・ルータ・Extractor（**実 Git 履歴の連続 6 コミット追従**） | `archsig-diff-check` / `visualize`、クレート分離（ファイル削除）時の `archsig.lock`、破壊的仕様変更時の `.law` 追従、`diff --impact` の圧縮率、`compose --internal-replace`、焦点平面商 $Q^*_F$ |
| **Exp 5** | **`honojs/hono`**<br>TypeScript (`aa9467bc`) | Edge ルータ（`SmartRouter`）・非可換ミドルウェア合成・JWT→JWKS 段階認証移行 | **2 並列 OK・3 並列 NG・4 並列 4 次の `compose --merge` スウォーム干渉**、加算デルタ合成、並列 `git worktree` での `.archmap` 衝突と `stale_handle` 連鎖、**`compose --migrate` の切り戻しヒステリシス** |
| **Exp 6** | **`hashicorp/raft`**<br>Go (`dd4346db`) | 分散合意アルゴリズム（ログ・コミット・スナップショット・クォーラム） | 分担スナップショット統合（`compose --assemble` / `--visibility`）、**実行トレースからの線形復元（`plan-obs --from-trace`）のトロピカル／閾値領域**、**`N = 8..128` パッチ（`1,152` Atom・`639` Law）の性能スケーリング** |

---

## 2. まず確認された ArchSig v0.6.0 の到達点 —— 高速ベースラインと実在 OSS 4 件での仕様不整合・欠陥発見

限界や課題を論じる前に強調すべき事実がある。リリース版 ArchSig v0.6.0 は、4 言語すべての実在 OSS に対して**極めて高速・省メモリに動作し、テストが通っている現行 OSS の本番コードから 4 件の実在バグ・仕様非対称・プロトコル上の盲点を実際に掘り当てた**。

### 2.1 日常規模から 1,152 Atom 規模までの基本実行性能

`N = 128` パッチ（`1,152` Atom 事実・`639` 不変条件）までの基本パイプライン（Exp 6 実測）および各 OSS 実験（Exp 1〜5）における単一バイナリの応答速度とメモリ使用量は次のとおりである。

- **日常規模（15〜58 アンカー、6〜12 Law）**: `fmt` / `lock` / `status` / `verify` / `triage` / `compose --visibility` / 単発 `solve` のすべてが **実時間 `6 ms 〜 50 ms`・最大 RSS `3.3 MiB 〜 14.0 MiB`** で完結した。
- **中〜大規模（`N = 128` パッチ、`1,152` Atom 事実、`639` 不変条件）**:
  - 一括記録 `archsig record --batch`: **`30.03 ms` / `21.73 MiB`**
  - 鮮度ロック `archsig lock`: **`34.55 ms` / `27.47 MiB`**
  - 全件検証 `archsig verify`: **`43.79 ms` / `36.02 MiB`**
  - 変更影響抽出 `archsig diff --impact`: **`46.71 ms` / `36.45 MiB`**

単一バイナリ Rust 実装としての基礎体力はすでに十分高く、後述する性能ボトルネックはすべて「前段の多項式変換（lowering）と部分集合列挙のスコープ切り出し」に局在していることが判明した。

### 2.2 実在 OSS の現行コードから実際に検出された 4 件の欠陥・仕様非対称

| 対象 OSS | 検出された実在コード上の現象（ファイル・行番号） | ArchSig v0.6.0 での検出経路と証拠 |
| --- | --- | --- |
| **1. `tokio-rs/axum`**<br>(`HEAD = b04b2988`) | **直近 PR `#3926` によるネスト経路エスケープ解除の非対称バグ**：`StripPrefix`（`axum/src/routing/strip_prefix.rs:200-220`）には二重波括弧 `{{` / `}}` のアンエスケープが入った一方、`SetNestedPath`（`axum/src/extract/nested_path.rs:94-109`）が未更新のまま取り残され、`NestedPath::as_str()` が生パターン `"/{{v1}}"` を返して URI 整合が崩れる。 | `C0` で定義した `RoutingSemantics.prefix_segment_boundary` を `C4 -> C5` へ進めた瞬間、`verify --snapshot c5 --locked`（`30 ms`）と `diff c4 c5` が `exit 1`（`refuted`）でピンポイント検出。 |
| **2. `rq/rq`**<br>(`b1762548`) | **① 子プロセス未隔離＋親専用 90 秒心拍リースによる二重実行**：`fork_work_horse` が `os.setpgrp()`（`rq/worker/worker_classes.py:72`）で子を親の死から切り離す一方、`StartedJobRegistry` の TTL（約 90 秒、`worker/base.py:1138`）を親だけが更新するため、親の `SIGKILL` 後に子 1 が生存したまま `cleanup()`（`registry.py:331-348`）が再投入し **2 ワーカー同時実行**が起きる。<br>**② 複数キュー `lpop`＋fork 前クラッシュによる孤児ジョブ永久消失**：複数キュー時は `IntermediateQueue` を使わず破壊的 `lpop`（`queue.py:1773`）で取り出し、親が `StartedJobRegistry` 登録後に子が `STARTED` へ遷移する前（`executions.py:100, 220-241`）に死ぬと、`cleanup()` が `status != STARTED` を `L314` でスキップした直後に `L347` の `zremrangebyscore` でキーだけ消去し、ジョブと後続 `Deferred` 依存ジョブが永久に宙に浮く。 | ① `tla export` → 状態空間幅優先探索（深さ 5・6 状態）→ `tla ingest`（`28.24 ms`, `tla_invariant_violated`）＋ `verify` で反証。<br>② `verify`（`18.72 ms`）で反証後、`solve`（`24.83 ms`）が現場の 3 通りの実修正案（再キュー投入 cost 1 / fork 前 `Started` 化 cost 3 / `Failed` 送り cost 5）を極小変更範囲つきで全列挙。 |
| **3. `medusajs/medusa`**<br>(`f33ce364`) | **① 20 桁有理 `BigNumber` と決済最小単位 `Math.round` の 1 セント不整合＋本番の誤差隠蔽ラッパー**：3 品目 `$30.00` への `$1.00` 横断割引が内部では `100/3 = 33.333...` セント（`totals/promotion/index.ts:19-35`）で計算され、`cart/index.ts:287-300` の `\|pendingDifference\| <= 0.01 ? 0 : diff` が 1 セント誤差を `0` に塗り潰す一方、決済プロバイダ変換部 `get-smallest-unit.ts:48-71` が品目別に `967` セントへ丸めるため全品返品合計 `2901` セントが決済額 `2900` セントを突破して `refundPayment_`（`payment-module.ts:1151-1161`）が例外で落ちる。<br>**② 割引適用の順序非可換バグと未ガード `cancelPayment`**：`promotion-module.ts:924-928` が `%` 値（`50`）と固定額（`100`）を同じ数値列 `value DESC` で並べるため適用順が逆転（`450 != 400`）し、`cancelPayment`（`L1225-1251`）は決済・返金済み状態を確認せず `canceled_at` を立てる。 | ① `solve --diagnose --rational-relax`（`10 ms`）が「`Q` 上では `dd = 1/3` で可解だが、`Z` 上では `mod 9` の素数冪障害と `Tor_1 != 0` により余り勘定なしでは修復不能」と即座に証明。<br>② `verify --all-words`（`30 ms` / `10 ms`）が最短反例操作列 `[apply_fixed_100_once, apply_pct_50_once]` と `[partial_refund_unguarded, cancel_payment_unguarded]` を直接合成。 |
| **4. `hashicorp/raft`**<br>(`dd4346db`) | **`installSnapshot` / `restoreSnapshot` における `commitIndex` 非更新の二相不変条件**：`raft.go:1953-1958`（および `api.go:658-662`, `raft.go:1186-1189`）はリモートスナップショット適用時に `setLastApplied` と `setLastSnapshot` を進めるが `setCommitIndex` を呼ばない（リポジトリ全体で `setCommitIndex` は 3 箇所のみ）ため、次の `AppendEntries` RPC まで一時的に `commitIndex < lastSnapshotIndex` となる。 | 分担モデル統合 `compose --assemble`（`h_cmp_d835d873ff73`）がナイーブな単調順序 `lastSnapshotIndex <= commitIndex` を `raft.go:1953-1957` で反証し、真の大域不変条件が `lastApplied <= max(commitIndex, lastSnapshotIndex)` であることを炙り出した。 |

---

## 3. 6 大 OSS 実験の個別定量結果と発見事項

### 3.1 Exp 1（Medusa / TypeScript）：異種算術の変換・初期立ち上げ摩擦・AI ごまかし修正 4 類型の実測

1. **立ち上げ摩擦と「静的解析では届かない意味論を LLM 読解で捉える強み」の実測確認**:
   - `archsig init` から整形・型検査・鮮度ロック完了（`253` 行の初期 DSL、`15` 対象・`72` 事実）までに **14 回の CLI 実行**を要した。引っかかった主な要因は、浮動小数点 `0.01` 拒否（`1/100` へ置換）、変数除算 `/` 拒否（分母払いへ変形）、`Z` フィールドから `Q` への埋め込み写像 `to_q(z)` 不在によるフィールド二重定義、`allow x.f = expr` の右辺必須構文（同梱 SKILL 記載漏れ）、および **`archsig fmt` がすべての `//` コメントを無言で削除する挙動**であった。
   - 72 件の観測事実のうち、仮に外部の静的解析器を使ったとしても機械的に取れる構造事実は **`22 / 72 (30.6%)`**（import 依存と定数宣言のみ）にとどまり、本丸である **`50 / 72 (69.4%)`** は複数ファイルをまたぐ式変形・丸め処理の意味読解であった。これは当初の設計どおり、**静的解析では原理的に取れないコードの意味論を LLM 読解を主入力として取り込み、計算核は言語パーサを持たず言語非依存に厳密計算へ専念する** という ArchSig の基本設計の妥当性を裏付けている。
2. **AI の報酬ハッキング（ごまかし修正）4 類型に対する v0.6.0 の耐性監査**:
   4 つの不変条件が違反（`refuted`）している初期スナップショット `v1` に対し、自律 AI エージェントが典型的に生成する 8 通りの「ごまかしパッチ」を入力して `verify` と `diff v1 v_hack*` の挙動を実測した。

| ごまかし修正の類型 | 模擬した AI パッチの内容 | `verify` 判定 | `diff v1 v2` 判定 | v0.6.0 の監査結果と露呈した抜け穴 |
| --- | --- | :---: | :---: | --- |
| **Hack 1: ゼロ埋め退化モック** | 品目数・割引額・決済額をすべて `0` に潰し `0 == 0` で等式を通す | `established` (`0`) | `established` (`0`)<br>`4 × invariant_fixed` | **すり抜け**：線形保存則の核に `0` が含まれるため、非退化存在条件がないと完全合格と誤認する。 |
| **Hack 2a: 例外握り潰し（核への退避）** | `try-catch` で `state = SwallowedError` に逃がし `when state == Completed` の該当組を 0 件にする | `established` (`0`)<br>(`3 not_applicable`) | `established` (`0`)<br>`4 × invariant_fixed` | **すり抜け**：検証組数が `1 -> 0`（形だけの成立）に落ちたのに、`diff` が `invariant_fixed`（修正完了）と誤報する。 |
| **Hack 2b: `complete` 宣言の削除** | `remove complete RefundRow;` で全称量化の網羅宣言を外す | **`undetermined` (`2`)**<br>（検知成功） | **`established` (`0`)**<br>`invariant_fixed` | **重大な健全性不整合**：`verify` は未決で止めるのに、**`diff` は `open_domain` 検査を飛ばして合格（`exit 0`）を返す**。また `forall x in owned<E>(s)` は `verify` でも `complete` を要求しない。 |
| **Hack 2c: 中間値の未観測化（`missing`）** | 都合の悪い返金額スロットを未記録（`missing`）にする | **`undetermined` (`2`)**<br>（検知成功） | — | **阻止成功**：Strong Kleene 評価器が 0 補完を拒否し `plan-obs` へ誘導。 |
| **Hack 3: 外側ラッパーによる誤差隠蔽** | 内部不整合を残したまま表面の `reported_pending_diff = 0` に丸める（Medusa 実コードと同型） | 表面のみ: `0`<br>内部 Law 込: **`1`** | 内部 Law 込:<br>**`refuted` (`1`)** | 内部保存 Law があれば阻止成功。ただし `plan-obs --check-fibers` は現スナップショット内の実例対しか比較しないため、**対象 1 件だと自明に合格（`exit 0`）する**。 |
| **Hack 4a: 1 点ハードコード** | 割り切れない 3 品目 `$30` 注文を削除し、割り切れる 1 品目 `$10` 注文 1 件だけに差し替える | `established` (`0`) | `established` (`0`)<br>`4 × invariant_fixed` | **すり抜け**：対象件数の減少やパラメータ多様性の崩壊を検知する機構がない。 |
| **Hack 4b: `--locked` 下での `.law` 緩和** | `archsig.lock` を触らずに `.law` の `== 0` を `<= 1` セント許容へ書き換え、`verify --locked` を実行 | **`established` (`0`)** | — | **重大なロック盲点**：**`archsig.lock` は `*.atoms` と `*.archmap` アンカーだけをハッシュ固定し、`*.law` と `ir_digest` をロックしていない**ため `--locked` を素通りする。 |

---

### 3.2 Exp 2（OpenFGA / Go）：非算術認可ロジック・複数 LLM 粒度衝突・「単独安全・結合漏洩」の実測

1. **旧版（n1018）からの飛躍と、非算術 DSL の 7 つの表現制約**:
   - `Z`/`Q`/`Fp` を 1 行も使わず、代数的データ型 `data`・`Set`・`Map`・`Ref`・`Owned`・`arrow`・`forall` だけで OpenFGA のマルチテナントキャッシュ分離と `WriteCommand` 重複排除規則（`483` 行）を記述し、`20〜30 ms` で検証・バグ 3 件の反証・有限修復（`finite_repair`）に成功した。偽の整数コード（`0, 1, 2`）が不要になった点は旧版からの大きな進歩である。
   - 一方で実コードから見えた非算術の壁は次の 7 点である：① `Map<Text, V>` と再帰 `data` キーの禁止、② `Map<Ref<E>, V>` にキー存在判定 `k in m` / `get(k)` がなく欠損キー参照で即 `exit 2` になる点、③ **ReBAC の核心であるグラフ推移閉包（到達可能性 $R^*$）が `non_structural_view_recursion` で書けない点**（Peano 自然数燃料 `HopFuel` による回避は深さ 2 で動いたが OpenFGA 既定深さ `25` や閉路メモ化にスケールしない）、④ 2 段以上の `owned by` 階層（`Cluster -> WriteTx -> WriteItem`）禁止、⑤ `Set<T>` の要素数 `|s|` と集合演算の不在、⑥ **`solve --optimize scope,cost` を付けると非算術問題を数値用 `repair_obs` に誤ルーティングして `exit 2` で失敗するバグ**（`--optimize` を外せば `finite_repair` で解ける）、⑦ `triage` が `Bool`/数値候補のみ対応し `data` 列挙型 `--candidate` で `exit 2` になる点。
2. **複数 LLM の「粒度不一致（1 対象 vs 2 対象分割）」が現行 v0.6.0 で解決不能であることの実証**:
   - 同じ `Bool` スロット上の LLM 間意見衝突は `archsig triage`（`20 ms`）が 3 個の極小衝突集合（MUS）を正確に抽出し、同一エンティティ型内の別名は `triage --aliases`（`10 ms`）が正しく統合・反証した（ただし異エンティティ型間は `--correspondence` を渡しても `alias_sort_mismatch` で失敗する）。
   - しかし、LLM A が `WriteCommand.Execute`（`write.go:81-115`）を **1 個の粗い対象**として観測し、LLM B が `validateWriteRequest`（`write.go:117-215`）と `GetDeleteWriteChangelogItems`（`sqlcommon.go:846-977`）の **2 個の細かい対象＋呼び出し矢印 `StepCallEdge`** に分割して観測した場合、両者は意味的に 100% 無矛盾であるにもかかわらず、**v0.6.0 の全経路が破綻した**（1 対 2 の `candidate alias` は推移律で `validate == exec` を強制して偽反証 `exit 1` となり、`compose --compare-reading` は内部矢印 `StepCallEdge` の粗い側の構造への対応先がなく `exit 2` となる）。これは AST パーサに頼らずとも `.archmap` のソース行区間（`path:L1-L2`）と関係矢印の上で [n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) の **Karoubi 冪等分裂＋内部辺収縮 E-graph 正規化**を行う機構が不可欠である直接の実験証拠となった。
3. **「単独では安全、合わせると漏れる（Safe Alone, Leaky Together）」の極性反転の実証**:
   - 単一キャッシュキーの項目不足に対しては、`compose --visibility`（`20 ms`）がわずか **1 件の観測対象から**不足フィールド `{store_id, ctx_tuple_digest}`（cost 2）を厳密合成し、無関係な `otel_span` を除外する威力を示した。
   - ところが、`Check`（対象リソースの変化のみ公開・ユーザ秘匿）と `ReadChanges`（匿名トークンの活動有無のみ公開・対象秘匿）が**単独ではそれぞれ秘密関係を 1 ビット曖昧に保つのに、両方突き合わせると秘密 `secret_bob_holds_merger_rel = true` が一意に漏洩する**状況をモデル化すると、v0.6.0 の `plan-obs --check-fibers` は**極性が完全に逆転**した——安全な単独エンドポイントに対して `refuted`（`expose_missing_field`＝「もっと公開せよ」と助言！）を返し、**秘密が完全漏洩した結合エンドポイントに対して `established`（`exit 0`）を返した**のである。また多パッチ `compose --visibility` も局所貼り合わせを検査するだけでマスク核の共通部分 $\ker(\pi_1) \cap \ker(\pi_2)$ を計算しない。これにより、公開十分性の双対である **純粋マスク核コホモロジー $\check{H}^1(\mathcal{U}, \mathcal{N}_\ell)$（`verify --info-flow`）** の必要性が実証された。

---

### 3.3 Exp 3（RQ / Python）：部分観測の威力と、不等式ガード・TLA+ 12 障壁による「1.77 倍のモデル二重管理税」

1. **部分観測 `plan-obs --interpretation --adaptive` による読解量の 99.58% 削減（と前段スライス欠如の発見）**:
   - ワーカー異常終了時の回復フィールド 3 個を `missing` のまま残すと、`verify` は安全に `undetermined`（`26.57 ms`）を返し、構文的 `plan-obs --from`（`23.69 ms`）は 3 個すべて（総コスト 6）を列挙した。
   - さらに 3 つの競合仮説を与えた意味的 `plan-obs --interpretation --adaptive`（`117〜125 ms`）は、除去反例証明書つきで**本当に結論を分ける 1 個の決定的観測だけ**に絞り込み、調査対象をリポジトリ全体 **`12,364` 行のうちわずか `52` 行（全体の `0.42%`、中核 6 ファイルの `0.74%`）** へ誘導した。
   - **同時に見つかったエンジンの弱点**：わずか 5 変数しか参照しない不変条件なのに、`chevalley` 構成可能射影がスナップショット全体の **全 `34` スカラー変数**（$\binom{34}{2} = 561$ 対）を多項式環に埋め込んだため、既定上限 `max_image_y_pairs = 256`（および `512`）を超過して一度 `exit 2` で止まった（影響範囲の 5 変数に事前スライスすれば $\binom{5}{2} = 10$ 対、**56 分の 1** に縮む）。
2. **不等式ガードの断崖と `tla export` の 12 障壁・`1.77 倍` の二重管理コスト**:
   - 有限制御（`JobStatus` × `Bool` = 24 制御位置）＋非有界 `Z` イベントカウンタのみの操作系では、`verify --all-words`（`safe_scheme`）が TLA+ なしで **`m0 = 0` の非有界安全証明（`32.27 ms`）** と **長さ 3 の最短反例語合成（`20.81 ms`）** を達成した。
   - しかし `when j.retries_left > 0` を 1 箇所入れた途端、自明なアフィン帰納不変条件（`retries_left >= 0 and executions + retries_left <= max_retries + 1`）であっても即座に `guarded_operation_requires_model_check`（`exit 2`）で停止した。
   - そこから自然な多エンティティ RQ モデル（`314` 行）を `archsig tla export` に渡すと、**1 回の実行につき最初の 1 エラーで止まる 12 段階の障壁**に直面した（複数エンティティ禁止、同一エンティティ型でも 2 引数操作禁止、**対象 Law が一切読んでいない未使用の `Ref`/`Option`/`Set`/`Text` フィールドすらスキーマにあるだけで `exit 69` 拒否**、`match`/`let`/`in {...}`/`forall` 拒否、`missing` スロット拒否、全 `Z` 変数の `--bound` 必須）。
   - その結果、`4 エンティティ + 1 arrow` を **22 スカラーフィールドの単一フラットエンティティに手作業で潰した別ワークスペース（`242`〜`366` 行＋毎回 12 個の `--bound` フラグ＝元の `314` 行に対し `+77%` / 合計 `1.77 倍` の二重管理）** を強いられ、しかも既定の `CHECK_DEADLOCK TRUE` がジョブ完了状態（`Finished`/`Failed`）をデッドロックと誤判定し、通過後も `bounded: true`（任意の `Retry(max=N)` に対しては未証明）にとどまった。

---

### 3.4 Exp 4（Axum / Rust）：実 Git 履歴の連続 6 コミット追従で見えた時間進化の 3 大法則

`tokio-rs/axum` の実コミット列 `C0 (14122ea)` → `C1 (9e517ad: tower-serve 分離)` → `C2 (0936b24: nest 末尾スラッシュ拒否)` → `C3 (d7d4a36: 1xx/204/304 Content-Length 抑止)` → `C4 (42236ec: Route の Arc 共有化)` → `C5 (b04b298: ネスト波括弧アンエスケープ＋Cookie 削除)` を単一ワークスペース（`c0..c5`、`58` アンカー・`12` Law 宣言）で追跡した。

| 実コミット遷移 | 変更ファイル数 | 検査アンカー数 | `fresh` | `line_shifted` | `stale_content` | `missing_file` | `lock --relocate` 自動修復率 | `diff --impact`（v0.6.0 ファイル単位 → 真のアンカー単位） |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| **`C0 → C1`** (`#3819` クレート分離・2 ファイル削除) | 16 | 40 | 34 (`85.0%`) | 2 (`5.0%`) | 1 (`2.5%`) | **3 (`7.5%`)** | 行ずれ **2/2 (`100%`)** | `4/12` (`33.3%`, **3.0x 圧縮**) → `4/12` |
| **`C1 → C2`** (`#3981` `nest` 末尾 `/` 拒否へ仕様変更) | 9 | 44 | 35 (`79.5%`) | 4 (`9.1%`) | 5 (`11.4%`) | 0 | 行ずれ **4/4 (`100%`)** | `6/12` (`50.0%`) → **`3/12` (`25.0%`, 4.0x 圧縮)** |
| **`C2 → C3`** (`#4019` RFC Content-Length 修正等) | 6 | 49 | 46 (`93.9%`) | 0 | 3 (`6.1%`) | 0 | —（全件意味変更） | `5/12` (`41.7%`) → **`2/12` (`16.7%`, 6.0x 圧縮)** |
| **`C3 → C4`** (`#3915` `Route` 内部 `Arc` 共有リファクタ) | 16 | 51 | 39 (`76.5%`) | **8 (`15.7%`)** | 4 (`7.8%`) | 0 | 行ずれ **8/8 (`100%`)** | `9/12` (`75.0%`) → **`3/12` (`25.0%`, 4.0x 圧縮)** |
| **`C4 → C5`** (`#3926` 波括弧＋`#4051` Cookie［単体 3 ファイル］) | 26 (単体 3) | 53 | 36 (`67.9%`) | **8 (`15.1%`)** | 9 (`17.0%`) | 0 | 行ずれ **8/8 (`100%`)** | 全体 `7/12` / `#4051` 単体 **`1/12` (12.0x 圧縮)** → **`2/12`** |
| **累計 (`C0 → C5`)** | **73** | **237** | **190 (`80.2%`)** | **22 (`9.3%`)** | **22 (`9.3%`)** | **3 (`1.3%`)** | **行ずれ `22/22 (100%)`・全ドリフトの `46.8%` を無編集自動修復** | 平均 `46.4%` (**2.16x**) → アンカー粒度なら **`23.3%` (4.29x 圧縮)** |

実コミットを追いかけて初めて露呈した重大な知見は次の 4 点である。

1. **ファイル削除・移動時の「過去スナップショット Catch-22」（`C0 → C1`）**:
   `C1` で `axum/src/serve/mod.rs` が別クレートへ分離削除された際、`c1 extends c0` 側で旧対象をすべて `--remove subject` しても、**`.archmap` の `origin` と `archsig.lock` がファイル全体でグローバル共有されている**ため、過去履歴 `c0` の `origin` が `MissingFile` となって **`verify --snapshot c1 --locked` すら `exit 65` で永久ブロック**された。旧 `origin` から `@` を外すと `observed_requires_anchor`（`exit 65`）、移動先へ書き換えると `orphaned_lock_anchor`（`exit 1`）、個別 `--rehash --anchor` は `unknown_anchor`（`exit 65`）となり、同梱 SKILL が禁じる裸の `lock --rehash` 以外に脱出経路がなかった。さらに `git diff --name-only`（`--no-renames` なし）はリネーム検出で旧パスを隠す罠も見つかった。
2. **動く仕様のファイブレーション $\pi: \mathcal{M} \to \mathcal{L}$ の実在証明（`C1 → C2`）**:
   `#3981` のように上流仕様そのものが意図的に変更（末尾 `/` 許容→拒否）されたとき、ワークスペースに単一版の `.law` しかないと、旧 Law のままでは `c2` が `invariant_regression`（バグ混入）と誤判定され、新 Law に書き換えると**過去の正しかった `c0, c1` が遡及的に `refuted` へ壊れ、`diff c1 c2` が `invariant_fixed` と歴史を書き換えてしまう**。各スナップショットが「どの版の Law ファイバー $\mathcal{L}_i$ の上の点か」を持つ構造が不可欠である。
3. **`compose --internal-replace` の同一内部変数衝突と、焦点平面商 $Q^*_F$ の圧縮効果（`C3 → C5`）**:
   `C3 → C4` の `Arc` 内部置換では、`BeforeLaw` と `AfterLaw` が同じエンティティの非公開フィールド名を共有すると外部結合と誤認して `closed_cover_law_dependency`（`exit 2`）になるが、前後の内部座標を分離すれば **`30 ms` で公開仕様 `pub_router_contract` 上の完全等価性を機械証明**できた。また `C5`（46 対象・60 辺）の生グラフは辺交差 35 超の塊になるが、判定繊維と由来を保存する **焦点平面商 $Q^*_F$** を構成すると **ノード `46 → 10`（4.6 倍圧縮）・辺 `60 → 11`（5.5 倍圧縮）・辺交差 `0`** に収まりつつ、`#3926` の `NestedPath` 違反だけを鮮明に分離できた。
4. **`diff s1 s2` の継承参照ノイズ**: `c_next extends c_prev` のたびに未変更の `Ref`/`arrow` が `@c0/x -> @c1/x` と文字列比較され、毎コミット `24〜38` 件の偽 `slot_changed` が出力された。

---

### 3.5 Exp 5（Hono / TypeScript）：2/3/4 並列 AI スウォーム PR マージと段階移行ヒステリシスの実測

1. **「2 本ずつなら全て緑、3 本合わせると壊れる」マージ干渉と、4 並列 4 次の重大な健全性バグ**:

| マージ検証シナリオ | 不変条件の型と構造 | 2 並列ペア全組 `(1,2),(2,3),(1,3)` | 3 並列（または 4 並列）`compose --merge` の実測結果 | 真の合流状態との整合 |
| --- | --- | :---: | --- | --- |
| **M1: 完全直交の 3 PR** (`ws_hono`) | 異種混在ワークスペース上の独立 `Q` スロット 3 箇所 | `established` (`0`)<br>(`22.95 ms`, `localize`) | **`undetermined` (`2`)**（無関係な `Bool` 不変条件が `multi_lift` 多項式化を汚染して停止） | 本来は安全に合流可能 |
| **M2-A: 線形予算枠超過** (`ws_m2_linear`) | `Q` 半空間 `b1 + b2 + b3 <= 10`（初期 `2+2+2=6`、各 PR が `4` へ引上げ） | 全 3 組 `established` (`0`)<br>(`4+4+2 = 10 <= 10`) | **`undetermined` (`2`)**（`multi_lift` が `<=` を拒否し、具体的な合流点 `4+4+4=12 > 10` の再評価も省略） | **違反（`12 > 10`）** だが反証できず未決止まり |
| **M2-B: 標準 `Bool` 3 者禁止** (`ws_m2_bool`) | `(cors_cred and csrf_xsite and jwt_cookie) == false` | 全 3 組 `established` (`0`) | **`undetermined` (`2`)**（`Bool` を `Z` 冪等元へ落とした後、`triple_lift` が体係数 `Q`/`Fp` を要求して失敗） | **違反（CSRF/認証突破）** だが未決止まり |
| **M2-C: $\mathbb{F}_2$ 多項式 3 次干渉** (`ws_m2_fp2`) | `p1 * p2 * p3 == 0 mod 2`（および `Q` 上の 3 次式） | 全 3 組 `established` (`0`) | **`refuted` (`1`)**（**`20.25 ms`**, `all_pairs_liftable: true, triple_lift_exists: false`, 3 次 Massey 障害証明書出力。互換組 `(1,2,4)` は `exit 0`） | **完全一致**（ただしトップレベル `findings[]` が空配列の UX 欠陥あり） |
| **M2-D: $\mathbb{F}_2$ 多項式 4 並列 4 次干渉** (`ws_m2_4way_quartic`) | `p1 * p2 * p3 * p4 == 0 mod 2`（4 次単項式、各 PR が 1 フラグを `1` に変更） | 2 並列全 6 組・3 並列全 4 組とも成立 | **偽の `established` (`exit 0`, `reevaluation_verified: true`) を返却！（`18.35 ms`）** | **重大な健全性バグ**：`multi_lift` が Artin 次数 3（`triple_lift`）で打ち切り、次数検査も 4 者合流点の実評価も行っていない |

2. **並列 AI スウォームを止める 3 つの実務ボトルネックの発見**:
   - **① 加算デルタの「点上書き潰れ」**：`allow ctx_var_slots = ctx_var_slots + d` で解いた PR でも、`solve` ハンドルが作用（`+1`）を捨てて終点値（`:= 2`）だけを保存するため、`+1` と `+2` のマージは合計 `4 <= 6` で安全なのに `2 != 3`（`merge_slot_conflict`）で偽反証され、逆に **2 本の独立な `+1` PR（JWT ペイロード追加と RequestID 追加）のマージは `1 + 1 + 1 = 3` ではなく冪等上書き `2` に潰れて偽合格（予算過小計上）** した。
   - **② 並列 `git worktree` での 100% 決定的な `.archmap` Git 衝突**：まったく別の TS ファイル（`cors` と `body-limit`）を触る 2 エージェントが `archsig record` を実行しても、単一 `.archmap` の `origin` 追記行と末尾 `snapshot` 閉じ括弧で **100% Git コンフリクト（2 ハンク）** が発生し、さらにダイヤモンド合流構文 `snapshot v3 extends v2_a, v2_b` が存在せず `exit 65` となった。
   - **③ グローバル `ir_digest` による $O(N^2)$ `stale_handle` 連鎖**：3 本の PR ハンドル `H1, H2, H3` を `v1` に対して解いた後、PR1 が `v2 extends v1` を追記した瞬間（`v1` 自体は 1 ビットも不変）、ワークスペース全体の `ir_digest` が変わり、待機中の `H2, H3` に対する `verify --on` / `compose --merge` / `diff --on` が **すべて `stale_handle`（`exit 65`）で即座に失効**した。100 並列スウォームでは 1 本マージするたびに残り全エージェントの再求解が走る。
3. **段階移行 `compose --migrate` の切り戻しヒステリシス（`PutPut` 破綻）見逃し**:
   - `HS256 JWT` → `some(jwk, jwt)` 並走ブリッジ（非対称 `RS256 kid` トークンが `+10` 蓄積）→ 旧 `HS256` への切り戻しを検証したところ、**`compose --migrate` は順方向だけでなく明示的な切り戻しクエリや往復クエリに対しても、スナップショット値とステップ後の不変条件義務を検証せず偽の `established`（`exit 0`, `"verified all 0 obligations"`）を返した**。一方、同じモデルに対する `verify --all-words`（`safe_scheme`）は **`19.80 ms`（$m_0 = 2$）でこの切り戻し破綻を正確に反証**した（ただし反例操作列の表示順が引き戻し順序で時間逆順に出力される）。

---

### 3.6 Exp 6（HashiCorp Raft / Go）：トレース復元の 3 レジーム特性と `N = 8..128` 局所消去の真のボトルネック

1. **実行トレース復元（`plan-obs --from-trace`）の 3 レジーム特性の発見**:
   - **レジーム I（線形 `Z` カウンタ：`inflight` 送受信）**: `N = 2` で最小 2 次元単模 $\mathbb{Z}$-加群実現（`rank = 2`, `snf = [1, 1]`）を厳密復元した。ただし `--max-state-dim N` が `rank <= N` ではなく **`rank == N` の等号検査**になっており、`N = 3, 4` を偽反証する不具合が見つかった。
   - **レジーム II（冪等トロピカル `max(T, c)`：Raft RPC の Term 更新）**: 真のトロピカル次元は `1` なのに、`Q` 上では到達値数 $K$ に比例する **$K$ 次元 One-Hot マルコフ DFA（3 値で `rank = 3`）へ過学習膨張**し、`Z` 上では `N = 3` でも **Smith 標準形の格子ねじれ `snf_diagonals = [1, 2, 10]`** が生じて自由 $\mathbb{Z}$-加群実現が反証された。
   - **レジーム III（`T + 1` と `max(T, τ)` の結合、および過半数クォーラム階段関数 `I[2*acks > voters]`）**: 前者は古典ハンケル階数が閾値 $\tau + 1$ に比例して膨張し、後者のクォーラム階段関数は任意のサイズ $M$ の反対角階段小行列を持つため **古典ハンケル階数が $\infty$ に発散して有限次元で決して閉じない**（さらに `N = 1` ではクォーラム到達前の語しか見ず `rank = 0` のゼロモデルへ誤退化する）。
2. **`N = 128` スケーリング実測で判明した「キャッシュヒット率 99.6% なのに高速化 0%」の真犯人**:

| パッチ数 `N` | Atom 事実数 (`9N`) | 不変条件数 (`5N-1`) | アリアドネ木深さ / 部分グラフ数 | `solve` アリアドネ Cold (`--no-cache`) | `solve` 同一入力 Warm (`v1`) | **1 パッチ更新 (`v2_tail` / `v2_head`)** | `solve --optimize scope`（全体 / 局所 5 変数 `Seg0`） |
| ---: | ---: | ---: | :---: | ---: | ---: | --- | --- |
| **8** | 72 | 39 | `depth = 7` / `15` | `23.5 ms` / `11.3 MiB` (`82M` 命令) | `10.0 ms` | `23.3 ms` (`+1`) / `23.5 ms` (`+7`) | `30.7 ms` (`exit 2`) / 局所: **`exceeds 64-bit mask`** (`72 > 64`) |
| **32** | 288 | 159 | `depth = 24` / `63` | `38.0 ms` / `20.5 MiB` (`302M` 命令) | `16.5 ms` | `42.4 ms` (`+1`) / `47.6 ms` (`+10`) | `382.1 ms` (`exit 2`) / 局所: `70.8 ms` (`exceeds 64-bit mask`) |
| **64** | 576 | 319 | `depth = 56` / `127` | `111.6 ms` / `35.0 MiB` (`1.48B` 命令) | `23.8 ms` | `114.3 ms` (`+1`) / `115.8 ms` (`+10`) | `2,765 ms` (`143 MiB`) / 局所: `194.1 ms` (`155 MiB`) |
| **128** | 1,152 | 639 | **`depth = 100`** / `255` | **`987.8 ms` / `76.9 MiB` (`17.8B` 命令)** | **`39.2 ms`** | **`1,010.4 ms` (`+1` ミス!) / `1,037.7 ms` (`+100` ミス!)** | **`21,184 ms` (`447 MiB`, `381.7B` 命令!)** / 局所: `662.7 ms` (`432 MiB`) |

- **決定的発見①（前段グローバル多項式化の支配）**：`N = 128` で末尾 1 パッチ（`p127`）だけを更新した `v2_tail` では、ディスク上の部分グラフキャッシュ **`255` 個中 `254` 個（`99.6%`）がヒット**し、各合併ノードのセパレータ行列も `1x1` スカラーにすぎない。にもかかわらず実行時間が **`1,010.4 ms`（Cold `987.8 ms` と同等で高速化 0%！）** かかった理由は、**部分グラフキャッシュを引く前の段階で、全 `639` 不変条件×全 `639` シンボリック変数を単一の巨大多項式環へ一括変換（lowering）する処理が $\sim O(N^{3.6})$（`N=64→128` で命令数 `12.0 倍`）を消費していたため**である。さらに貪欲消去が **深さ `100` の一本道に近い細長い木（caterpillar tree）** を作るため、先頭 `p0` の 1 箇所変更で `+100` 個のキャッシュが連鎖失効した。
- **決定的発見②（`--optimize scope` の 4 重ブロッカー）**：`--optimize scope[,cost]` はアリアドネ経路を使わず `repair_obs` へ飛び、① 上限 `max_pareto_scopes=256` の $O(1)$ 事前検査をせずに **`21.2 秒`・`447 MiB` 計算した後に上限エラーで落ち**、② わずか 5 変数の局所変更でもスナップショット全体の `1,152` 事実を切り出さず **ハードコードされた `u64`（64 ビットマスク上限 `72 > 64`）で破綻**し、③ 64 事実以下でも $O(4^k)$（`k=8` で `4.04 秒`）かかり、④ Exp 1 で見つかった **`scope_empty` パラメータ優越バグ**により違反スナップショット上で空変更を返して真の修復範囲を隠してしまう。
- **決定的発見③（`compose --assemble` の無言分裂）**：`--join repl1.node_id==fsm1.peer_node_id` を明示しても、`correspondence` 側に遅延しうる値フィールド（`commit_index`）を含めると、値の不一致（`100 != 90`）時にエラーにせず **2 つの別対象へ無言で分裂させて `established`（`exit 0`）を返す**挙動が確認された。

---

## 4. 実測から抽出された 10 の横断的洞察（机上構想の検証・修正・新発見）

6 つの実験結果を突き合わせると、個別の不具合を超えた **10 の構造的洞察** が浮かび上がる。

```mermaid
flowchart TD
  subgraph Fix["A. 机上構想を修正・精緻化する3つの発見"]
    I1["洞察1: <1ms化の真の前提は\nNice木の前段にある『パッチ局所疎IR変換\n＆影響範囲スライス』だった"]
    I2["洞察2: LLM意味読解×plan-obsの威力実証\n静的解析が取れない意味論をLLMが捉え\nplan-obsが読解対象を全体の 0.42% へ誘導"]
    I3["洞察3: トレース復元の3レジーム特性\n古典線形Hankelではmaxと閾値階段が発散\n→ トロピカル(max,+)＆閾値分割核が必須"]
  end

  subgraph New["B. 実測で初めて露呈した健全性・スウォーム・時間進化の3大盲点"]
    I4["洞察4: 現行v0.6.0の5つの健全性・ごまかし穴\n(.law未ロック / diffのcomplete漏れ / when空振り\n/ 4並列4次打切り / 移行ロールバック＆無言分裂)"]
    I5["洞察5: 100並列AIスウォームの3大実務障壁\n点上書きによる加算(+1)+(+1)→(+1)潰れ\n/ stale_handle O(N^2)連鎖 / .archmap決定的Git衝突"]
    I6["洞察6: 実Git履歴追従の時間法則\nファイル削除時の過去snapshot Catch-22\n/ 動く仕様 π:M→L / アンカー粒度impact (2〜3倍精密化)"]
  end

  subgraph Bridge["C. 非算術・ガード・AI協調・DXを貫通する4つの設計要件"]
    I7["洞察7: 不等式ガードと1.77倍TLA+二重管理税の解消\nverify --all-words内の有理Farkas/SOS帰納・ランキング検査\n＋多エンティティTLA+直接コンパイル"]
    I8["洞察8: 非算術グラフ・コンテナと最適化ルーティング統一\n有限閉包ドメイン上の到達可能性 reachable<E>\n多段owned by・疎Map.get・finite/algebraic --optimize統合"]
    I9["洞察9: 複数LLM粒度不一致と集約漏洩の実験的証明\n1対2対象分割での全経路破綻 → Karoubi/E-graph矢印収縮\nSafe Alone Leaky Togetherの極性反転 → 純粋マスク核 H^1"]
    I10["洞察10: 異種算術埋め込みと現場UXの必須規律\n量子化射 to_q(z:Z):Q・2軌道交換子検査 --commute\n焦点平面商 Q*_F 出力・fmtコメント保持・時間順反例語"]
  end

  Fix --> Target["SHIGURE v2 & ArchSig v0.7.0 設計反映 (n1023改訂)"]
  New --> Target
  Bridge --> Target
```

1. **【洞察 1：`< 1 ms` 増分計算の真の前提条件】Nice 木 Schur 補元の前に「前段の影響範囲スライスとパッチ局所疎 IR 変換」が要る**
   [n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) ではソルバ内部の消去木（貪欲木 $O(P^3)$ → 平衡 Nice 木）に注目していたが、実測により **ソルバに入る前のグローバル多項式変換 $O(N^{3.6})$ と未スライスの変数埋め込み** が `shigure_solve`（`99.6%` キャッシュヒットでも `1.01 秒`）、`repair_obs`（`21.2 秒`・`u64` 64 ビット上限爆発）、`chevalley`（`plan-obs` で 56 倍の余分な S 対）、`multi_lift`・`diff`・`visibility`（無関係な `Bool`/`Q`/`<=` によるタスク汚染）の共通原因であることが判明した。**セパレータ有効層 $\mathcal{C}^*_T$ による前段スライス（パッチ局所疎 IR）＋平衡 Nice 木 Schur 補元＋単一バイナリキャッシュ** の 3 要素統合で初めて `< 1 ms` が達成される。
2. **【洞察 2：`plan-obs` と `triage` が存在する本質的理由の実証】AST に頼らず LLM 読解を主役に据えたまま、精度と再現性を幾何学で担保する**
   理想は AST や言語固有ツールにすら頼らず、あらゆる言語・フレームワークの意味論を **LLM によるコード読解** だけで扱いきることである。ただし現実には LLM 単体には読解範囲・精度の揺れ・再現性の限界があるため、必要な箇所で静的解析や実行観測も併用せざるをえない——**まさにそのギャップを埋めるためにこそ `plan-obs` や `triage`、`archsig.lock` が存在する**。実際に今回の実験でも、Medusa・RQ・Hono は外部の静的解析器を一切動かさない純粋な LLM 読解だけで実在バグを掘り当て、さらに RQ（`12,364` 行）では **`plan-obs --interpretation --adaptive` が LLM の読むべき箇所をわずか `52` 行（全体の `0.42%`）へ誘導**して精度と効率を両立させた。したがって v0.7.0 が進むべき本筋は、AST 抽出器への依存を深めることではなく、**① `plan-obs` を高速化して LLM 読解を常に `< 1%` の急所へ集中させること、② 複数 LLM 読解の揺れを行区間正規化・`triage`・ロックで確実に束ね、精度と再現性の補強が必要な箇所だけ外部 `static_analysis` / `runtime_observation` を重ねること**である。
3. **【洞察 3：ブラックボックストレース復元の拡張】非可換 Fliess–Hankel に「トロピカル $(\mathbb{Z}_{\max}, \max, +)$・閾値分割ハンケル核」を統合する**
   分散系・業務系に頻出する `max(term, rpc_term)`、`min(cap, x)`、クォーラム閾値 `2 * acks > voters` に対し、古典線形ハンケル行列は `Q` 上の $K$ 次元 DFA 過学習、`Z` 上の人工的 SNF ねじれ `[1, 2, 10]`、あるいは階数 $\infty$ 発散を起こす。SHIGURE v2 のトレース復元と候補 Law 発掘には、環上の線形実現と並んで **トロピカル半加群実現と区分アフィン閾値実現** が必須である。
4. **【洞察 4：現行 v0.6.0 の 5 つの健全性・ごまかし修正の穴】`.pcc` と `diff --audit-patch` は理論的装飾ではなく今すぐ塞ぐべき防壁である**
   ① `archsig.lock` の `.law` 未ロック（`--locked` 下での Law 弱体化素通り）、② `diff` の `open_domain` `complete` 検査漏れ、③ `when` ガード空振り（`SwallowedError` 等による該当組 `0` 件化）やゼロ埋めモック・対象削減を `diff` が `invariant_fixed` と誤認してしまう問題、④ `compose --merge` の 4 並列 4 次 Artin 次数 3 打ち切りによる偽 `established`、⑤ `compose --migrate` の切り戻し未検証と `compose --assemble` の無言分裂——これら 5 つはすべて実測で再現された。v0.7.0 の `.pcc` カーネルと `diff --audit-patch` はこれらを根絶する中核防衛線となる。
5. **【洞察 5：並列 AI スウォームの 3 大実務要件】「点ではなく作用射（Endomorphism）の合成」「スナップショット局所ハンドル」「分割 `.archmap` とダイヤモンド継承」**
   20〜100 並列のエージェントを本当に回すには、① `solve` ハンドルと `.pcc` が終点値 `x := 2` ではなく **作用射 `x -> x + 1`（アフィン変換・集合合併など）** を保持して可換作用の pushout（`+1` と `+1` で `+2`）を計算すること、② ハンドルの有効性ダイジェストをグローバル `ir_digest` ではなく **`(schema_slice, cone_law_digest, base_snapshot_digest)`** に局所化し `compose --rebase` で $O(1)$ 輸送すること、③ `maps/*.archmap` のファイル分割記録と多親ダイヤモンド合流 `snapshot v3 extends v2_a, v2_b` で Git 衝突をゼロにすることが不可欠である。
6. **【洞察 6：実 Git 進化の幾何】スナップショット到達可能ロック・動く仕様ファイブレーション $\pi: \mathcal{M} \to \mathcal{L}$・アンカー粒度影響範囲**
   数ヶ月〜数年の Git 履歴を単一ワークスペースで追うには、① `archsig.lock` の鮮度検査を **`--snapshot S` から到達可能な現行 `origin` のみ** にスコープしてファイル削除コミットでの過去履歴 Catch-22 を解消し、② 各スナップショットが **版付けされた Law ファイバー $\pi(c_i) = \mathcal{L}_i$** を参照して「仕様変更 $\Delta\mathcal{L}$」と「不変 Law 上の水平輸送・回帰」を分離し、③ `diff --impact` がファイル単位ではなく **`lock --relocate` 後の内容変更アンカー区間（`git diff --no-renames` 行範囲）** を使って影響範囲をさらに 2〜3 倍絞り込む必要がある。
7. **【洞察 7：不等式ガードと TLA+ 二重管理税 `1.77x` の解消】`verify --all-words` 内の有理 Farkas/SOS 帰納・ランキング検査＋多エンティティ TLA+ 直接出力**
   リトライやリース等の区分アフィン不等式ガードに対しては、いきなり TLA+ へ丸投げせず、まず SHIGURE v2 Core 2 の **構文的有理 SOS / Farkas 帰納不変条件・辞書式ランキング恒等式** で非有界証明（`bounded: false`）を `< 20 ms` で試みる。そして並行インターリーブ検査で `tla export` を使う際も、`let`/`match`/`in`/`Option`/未使用フィールドを自動脱糖・射影し、スナップショット内の複数エンティティ集合をそのまま TLA+ 関数配列 `[Jobs -> ...]` へ出力することで、**モデル二重管理コスト（`+77%`）をゼロ**にする。
8. **【洞察 8：非算術ドメインの表現力と `--optimize` の完全統一】**
   `complete` 済み有限スナップショット上で多項式時間決定可能な **グラフ推移閉包 `reachable<Arrow>(u, v)`**、任意の非巡回 **多段 `owned by` 木**、疎な **`Map.get(k): Option<V>` と `Set` 濃度 `card(s): Z`** を導入し、`solve --optimize scope,cost`・`triage`・`verify --closed-scope` が有限 `Bool`/`data` と代数環 `Z`/`Q`/`Fp` を分断なく統一処理できるようにする（あわせて `repair_obs` の `scope_empty` 隠蔽バグを修正する）。
9. **【洞察 9：複数 LLM 読解の正規化と複数出力の集約漏洩監査の実験的裏付け】**
   OpenFGA での「1 対象 vs 2 対象＋内部呼び出し辺」の全経路破綻が、AST 非依存の **ソース行区間・関係矢印上の Karoubi 分裂・内部辺収縮（`contract Edge -> id`）** の必要性を証明し、`Check`＋`ReadChanges` での極性反転が **純粋マスク核層 $\mathcal{N}_\ell$ の $\check{H}^1$ 集約漏洩検査（`verify --info-flow`）** の必要性を証明した。いずれも実対象 1 件に依存しない **多様体・制約充足空間上の記号的ファイバー分離** として実装する必要がある。
10. **【洞察 10：異種算術の量子化射と開発者体験（DX）の細部規律】**
    内部有理演算 `Q` と外部決済整数 `Z` を結ぶ明示的な埋め込み **`to_q(z: Z): Q`**（離散アラケロフ高さ $h_{\mathrm{Ar}}$ の基礎）、2 操作の非可換性を 1 コマンドで検査する **`verify --commute op1 op2`**、可視化向けに全不変条件の成否と焦点平面商 $Q^*_F$ を一括出力するグラフ出力、`archsig fmt` における **`//` コメント保持と論理式の適度な改行**、`safe_scheme` 反例語の時系列順表示、`--max-state-dim N` の `rank <= N` 修正、`lock --rehash-schema` / `--prune-orphans` の整備が、現場定着の決定打になる。

---

## 5. SHIGURE v2 & ArchSig v0.7.0 への反映サマリ（[n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) への接続）

今回の実測結果を踏まえ、[n1023](n1023_shigure_v2_and_archsig_v0_7_0_design.md) の構想は次のとおり強化・優先順位付けされる。

| `n1023` の領域 | 実測前の想定（Before） | 6 大 OSS 実測を踏まえた進化（After） |
| --- | --- | --- |
| **最優先の土台（Phase 0 / Core 0 新設）** | `Core 1`（Nice 木 Schur 補元）から着手 | **「健全性 5 穴の閉鎖」と「前段の影響範囲（COI）スライス＆パッチ局所疎 IR 基盤」を全エンジンの共通入口（Core 0）として最優先整備**し、その上に平衡 Nice 木 Schur 補元を載せる。 |
| **ハイブリッド観測（第II部 §3.2）** | 第1層 AST 抽出が事実の 70〜85% を確定する記述が混在 | **本体に言語パーサを持たず LLM 意味読解を主入力とする ArchSig 本来の強みを堅持**しつつ、**`plan-obs` 意味的 VOI による `< 1%`（0.42%）への LLM 読解誘導**と SKILL 経由の外部静的解析・実行観測ハブ連携として整理。 |
| **並列マージと `.pcc`（第I部 §2.2 / 第II部 §3.3, §3.5）** | 多重平方零環 $R_k$ による $k$-並列干渉 $\mathfrak{o}_k$ と `.pcc` 検算 | 次数 3 打ち切りを廃した一般 $k$-並列多重平方零持ち上げ＋**具体点での再評価の必須化**に加え、**「終点値ではなく作用射 $\tau$（加算・集合作用）の pushout」**、**スナップショット局所ハンドル＆`--rebase`**、**分割 `.archmap` と多親ダイヤモンド継承** を追加。 |
| **不等式ガード・TLA+・トレース復元（第I部 §2.2–2.3）** | 構文的有理 SOS と TLA+ 連携、非可換 Fliess–Hankel | `verify --all-words` 内での高速 Farkas/有理 SOS 帰納・ランキング証明を先行させ、**多エンティティ直接 TLA+ コンパイルで `1.77x` 二重管理税を撤廃**。トレース復元には **トロピカル $(\max,+)$・閾値階段ハンケル核** を追加。 |
| **時間進化・ごまかし修正・非算術（第I部 §2.5 / 第II部 §3.5–3.6）** | 動く仕様 $\pi:\mathcal{M}\to\mathcal{L}$、退化 3 分類、段階移行 $R_{\mathrm{slack}}$、集約漏洩 $\check{H}^1$ | Axum 6 コミット追従で実証された **スナップショット到達可能ロック＆版付き Law ファイバー束縛**、Medusa で実証された **`archsig.lock` の `.law` 固定＋`witness required` 非退化条件＋`when` 空振り検知**、OpenFGA で実証された **有限到達可能性 `reachable<E>` と記号的ファイバー分離による `verify --info-flow`** を組み込む。 |

---

## 参照

- [n1023: SHIGURE v2 と ArchSig v0.7.0 構想ノート — ソフトウェア進化を計算可能にする](n1023_shigure_v2_and_archsig_v0_7_0_design.md)
- [n1025: リリース版 ArchSig v0.6.0 による 6 領域の異分野自由実験とソフトウェア工学への逆輸入](n1025_archsig_v0_6_0_creative_play_and_reverse_imports.md)
- [n1026: リリース版 ArchSig v0.6.0 による「技術的負債」の第一原理実測と `tools/archsig` 自己解剖](n1026_archsig_v0_6_0_technical_debt_first_principles.md)
- [n1018: ArchSig 実践検証の振り返りと共通構造の強み](n1018_archsig_practical_validation_retrospective.md)
- [n1022: ArchSig v0.6.0 の強みと論文に向けた研究課題の棚卸し](n1022_archsig_v0_6_0_research_inventory.md)
- [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md) / [ArchSig 公開用語集](../tool/archsig_terminology.md)
- [SHIGURE 論文リポジトリ原稿](../../outreach/paper/shigure/README.md)（[arXiv:2612.22869](https://arxiv.org/abs/2612.22869)）
