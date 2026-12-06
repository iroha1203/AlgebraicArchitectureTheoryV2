# ArchSig v0.6.0 CLI ワークフロー

## 目次

1. [全 11 サブコマンド一覧](#1-全-11-サブコマンド一覧)
2. [主要フラグと共通オプション](#2-主要フラグと共通オプション)
3. [プロジェクトマニフェスト（`archsig.project/1`）](#3-プロジェクトマニフェストarchsigproject1)
4. [出力形式・詳細度・保存先](#4-出力形式詳細度保存先)
5. [終了コード体系](#5-終了コード体系)
6. [21 種の判定不能理由（`SilenceReason`）の読み分けと対処](#6-21-種の判定不能理由silencereasonの読み分けと対処)
7. [50 種の SHIGURE 計算上限一覧（`--shigure-limit`）](#7-50-種の-shigure-計算上限一覧--shigure-limit)

---

## 1. 全 11 サブコマンド一覧

すべてのオプションは `--flag value` と `--flag=value` の両形式を受け付ける。単数フラグの重複、未知フラグ、位置引数、必須フラグ欠落は `usage`（exit `64`）。

| コマンド | 用途 | 構文 |
| --- | --- | --- |
| `digest` | スキーマ（Atom 定義）の manifest と canonical SHA-256 digest を直接取得（一時 Law 不要） | `archsig digest --atom-definition D [--atom-definition D ...] [--project FILE] [共通]` |
| `check` | スキーマ・設計ルール・観測データ（SHIGURE 宣言含む）の静的検査。計算は実行しない | `archsig check --atom-definition D ... --law L [--archmap A] [--project FILE] [--out DIR] [保存/共通]` |
| `inspect`（入力） | 原始宣言・通常宣言・28 種 SHIGURE 宣言・出典・記録区分・snapshot・未観測スロットを一覧 | `archsig inspect --atom-definition D ... [--law L] [--archmap A] [--project FILE] [共通]` |
| `inspect`（結果） | 保存済み `result.json`（`archsig.result/4` のみ対象、基本チェックの `nodes` 参照展開含む）から指定回答を抽出 | `archsig inspect --result DIR [--answer ID ...] [--evidence] [共通]` |
| `run` | 基本チェック・修復の 19 問い（`needed` を含む）と SHIGURE エンジンの 25 問いの計 44 問いを依存順に実行 | `archsig run --atom-definition D ... --law L --archmap A (--ask 'ID=Q' ... \| --ask-file PATH) [--project FILE] [--out DIR] [--reuse OLD_DIR] [--root REPO_DIR] [--detail concise\|full] [--shigure-limit KEY=N ...] [保存/共通]` |
| `reobserve` | 変更前後（`--before-*` と現在側）を一プロセスで再検証・比較（基本チェック・SHIGURE 対応。`--alignment` は分担モデル統合専用で SHIGURE 併用不可） | `archsig reobserve [--before-atom-definition D ...] [--before-law L] --before-archmap A (--before-ask 'ID=Q' \| --before-ask-file PATH) --atom-definition D ... --law L --archmap A (--ask 'ID=Q' \| --ask-file PATH) [--alignment JSON] [--out DIR] [--detail concise\|full] [--shigure-limit KEY=N ...] [保存/共通]` |
| `evidence`（単体） | 指定 `snapshot/atom` の既存参照とローカルファイルの SHA-256・UTF-8 byte span・抜粋を照合 | `archsig evidence --archmap A --atom SNAP/ATOM ... [--source ID=FILE ...] [--project FILE] [共通]` |
| `evidence`（一括） | `--root` 下の全登録 `sources` と全 `observed` Atom（差分 snapshot 展開後）を一括鮮度検証 | `archsig evidence --archmap A --root REPO_DIR --all [--source ID=FILE ...] [--project FILE] [共通]` |
| `impact` | `--root` の古い観測 Atom から影響範囲（`invalidation_cone`）を計算し影響・無影響を分類 | `archsig impact --atom-definition D ... --law L --archmap A --root REPO_DIR [--ask 'ID=Q' ...] [--ask-file PATH ...] [--source ID=FILE ...] [--project FILE] [共通]` |
| `law-fibers` | 完全列挙した有限対応表 JSON について「同じ観測値ならルール判定も一致するか」を検査 | `archsig law-fibers --table TABLE [共通]` |
| `tla` | ArchSig モデルから TLA+ 仕様（`.tla`/`.cfg`/対応表）を導出し（`tla export`）、TLC ログ・反例トレースを根拠付きで ArchMap へ還流（`tla ingest`） | `archsig tla (export \| ingest) ... [保存/共通]` |
| `version` | 製品版と `semantics` を JSON 出力（既定 JSON 出力は `--version` 単体でも同等） | `archsig version [--format json\|pretty\|human]` |
| `help` | 入力を読まずコマンドヘルプを表示し exit `0`（`--help` / `-h` / `COMMAND --help` 同等） | `archsig help [check\|run\|reobserve\|digest\|inspect\|evidence\|impact\|law-fibers\|tla\|version]` |

- `reobserve` で `--before-atom-definition` または `--before-law` を省略すると現在側のファイルを引き継ぐ。
- `--atom-definition`・`--before-atom-definition`・`--ask`・`--before-ask`・`--ask-file`・`--before-ask-file`・`--shigure-limit`・`--answer`・`--atom`・`--source`・`--bound`・`--param` は反復指定できる。重複した問い ID・`--atom`・`--source`・`--bound`・`--param` キーは拒否される。

## 2. 主要フラグと共通オプション

| フラグ | 対象コマンド | 動作 |
| --- | --- | --- |
| `--project FILE` | `check` / `run` / `digest` / `inspect` / `evidence` / `impact` / `tla export` | `archsig.project/1` マニフェストを読み込む（CLI 明示フラグが優先。暗黙のファイル探索は行わない） |
| `--ask 'ID=QUESTION'` | `run` / `reobserve` / `impact` | 問いを 1 件指定する。`$id` 参照を含むため POSIX shell では必ず単一引用符で囲む |
| `--ask-file PATH` | `run` / `reobserve` / `impact` | 1 行 1 問いのファイルを読む（空行と `#` コメント行を無視。`-` 指定時のみ stdin から読込） |
| `--before-ask-file PATH` | `reobserve` | 変更前側の問いファイルを読む |
| `--root REPO_DIR` | `evidence` / `impact` / `run` / `tla ingest` | `evidence --all` と `impact` では実ファイル鮮度検証の基準ディレクトリ、`run` では `shigure_multisource` の `triage_items[].locations` へ 1-based 行範囲を付与し、`tla ingest` では `Location.path` 相対化の基準ディレクトリとして用いる |
| `--all` | `evidence` | `--root REPO_DIR` と併用し、全 `sources` と全 `observed` Atom を一括検査（`archsig.evidence.report/1`） |
| `--source ID=FILE` | `evidence` / `impact` | source ID をローカルファイルへ明示対応づける（最初の `=` で分割） |
| `--format json\|pretty\|human` | 全コマンド（`help` 除く） | 既定は 1 行の `json`。人間確認や調査時は `pretty` または `human`（スニペット・キャレット・`suggestions`・`hint` 付き）を使う |
| `--detail concise\|full` | `run` / `reobserve` | SHIGURE 回答の stdout 詳細度。既定 `concise` は結論と代表反例へ要約し `omitted_fields`・`detail_hint` を付与する。全量証明を stdout で読む場合は `--detail full`（`--out` の `result.json` は常に全量保存） |
| `--out NEW_DIRECTORY\|FILE` | `check` / `run` / `reobserve` / `tla` | `check`/`run`/`reobserve` は結果 `result.json` と入力コピー `inputs/`、`tla export` は `.tla`/`.cfg`/`tla-mapping.json`、`tla ingest` は還流済み `archsig.archmap/2` を保存する。既定では既存パス上書きおよび symlink 上書きを拒否する |
| `--create-parents` | `check` / `run` / `reobserve` / `tla` | `--out` の不足する親ディレクトリを自動作成する |
| `--overwrite` | `check` / `run` / `reobserve` / `tla` | 一時ディレクトリ／一時ファイルでの検証成功後に既存の `--out` を原子的に置換する |
| `--no-fsync` | `check` / `run` / `reobserve` / `tla` | 保存時の `fsync`（`sync_all`）を省略する（一時・テスト用途向け） |
| `--reuse OLD_DIRECTORY` | `run` | 保存済み出力を非信頼候補として現在入力から再検査する。SHIGURE 問いには再利用せず `warnings` を出して現在入力から再計算する |
| `--jobs N` | `version` / `help` 除く全コマンド | 並列ワーカー数（既定 `1`）。SHIGURE 独立 wave 実行および `evidence --all` / `impact` のハッシュ照合を `--jobs 1` とバイト同一で決定論的に並列化する |
| `--timeout DURATION` | `version` / `help` 除く全コマンド | 協調的打ち切り時間（`ms` / `s` / `m` / `h` の正整数、例 `500ms`, `30s`, `2m`, `1h`）。超過時 exit `124`、`details.reason: "timeout"` |
| `--shigure-limit KEY=N` | `run` / `reobserve` | SHIGURE の 50 種リソース上限を個別に上書きする（正整数、反復可） |
| `--max-file-bytes N` | `version` / `help` 除く全コマンド | 入力・保存結果の読込バイト上限（既定 `67108864` = 64 MiB） |
| `--verbose` / `--progress` | `version` / `help` 除く全コマンド | 実行フェーズと各問いの進捗を stderr へ出力する（stdout の JSON を汚さない） |

## 3. プロジェクトマニフェスト（`archsig.project/1`）

同じ対象リポジトリに対して `digest`・`check`・`inspect`・`run`・`evidence`・`impact`・`tla export` を繰り返し呼ぶ場合は、明示的なマニフェスト JSON を作成して `--project FILE` で渡す。`null`・未知欄・重複キーは禁止。

```json
{
  "format": "archsig.project/1",
  "semantics": "archsig/0.6.0",
  "atom_definitions": ["definitions.json"],
  "law": "laws.law",
  "archmap": "observation.json",
  "asks": [
    "c=check(Order.Conserved,bind.s=@v/order1)",
    "s=shigure_solve(Order.Adjust)"
  ],
  "max_file_bytes": 67108864,
  "shigure_limits": {
    "max_buchberger_pairs": 8192,
    "max_bigint_bits": 32768
  }
}
```

- 必須欄: `format`（`"archsig.project/1"`）、`semantics`（`"archsig/0.6.0"`）、`atom_definitions`（非空の文字列配列）、`law`（文字列）。
- 任意欄: `archmap`、`asks`、`max_file_bytes`、`shigure_limits`。
- パスはマニフェストファイル所在ディレクトリ基準の相対パスまたは絶対パスで解決される。

## 4. 出力形式・詳細度・保存先

| コマンド | stdout の形式（正常・数学的反証・未決） | stderr の形式（実行失敗・中断） |
| --- | --- | --- |
| `digest` | `archsig.digest/1`（`inputs`, `vocabularies[].{namespace, version, digest, dependencies, manifest}`） | `archsig.receipt/1` |
| `check` | `archsig.receipt/1`（`--out` 指定時は `result` パス付き） | `archsig.receipt/1` |
| `inspect`（入力） | `archsig.inspect/1`（`vocabularies`, `primitives`, `declarations?`, `shigure_declarations?`, `sources?`, `origins?`, `snapshots?`, `missing_slots?`） | `archsig.receipt/1` |
| `inspect`（`--result`） | `archsig.inspect-result/1`（`answers` の結論・反例・位置、`--evidence` で全量証拠と `inputs`） | `archsig.receipt/1` |
| `run` | `archsig.summary/1`（`answers[]`, `result?`, `issues?`, `warnings?`） | `archsig.receipt/1` |
| `reobserve` | `archsig.reobservation.summary/1`（`previous`, `current`, `shigure?`, `assembly?`） | `archsig.receipt/1` |
| `evidence` | 単体: `{atoms, origins, sources, verification}` / `--all`: `archsig.evidence.report/1`（`all_fresh`, `counts`, `sources`, `observed_atoms`, `stale_atoms`） | `archsig.receipt/1` |
| `impact` | `archsig.impact/1`（`has_impact`, `freshness`, `counts`, `delta`, `invalidation_cone`, `outside_cone_coords`, `affected`, `unaffected`, `provenance`） | `archsig.receipt/1` |
| `law-fibers` | `{scope, source_count, law_count, adequate_on_table, vacuous, q_partition, joint_law_partition, counterexamples, descent?}` | `archsig.receipt/1` |
| `tla` | `export`: `archsig.tla-export/1`（`module`, `correspondence_kind`, `bounded_variable_count`, `files`, `counts`） / `ingest`: `archsig.tla-ingest/1`（`verdict`, `correspondence_kind`, `ingested_origin_mode`, `states_generated`, `distinct_states`, `depth`, `counterexample_length`, `deadlock`, `type_ok_violated`, `snapshot_id`） | `archsig.receipt/1` |
| `version` | `{"product":"archsig","version":"0.6.0","semantics":["archsig/0.6.0"]}` | `archsig.receipt/1` |

- `--out DIR` 保存時の構成:
  - `check` / `run`: `DIR/inputs/definitions/0.json`（連番）、`DIR/inputs/law.law`、`DIR/inputs/archmap.json`、`DIR/result.json`（`archsig.result/4`、`inspect --result DIR` の対象）。
  - `reobserve`: `DIR/inputs/definitions/{previous,current}-0.json`（連番）、`DIR/inputs/{previous,current}.law`、`DIR/inputs/{previous,current}.archmap.json`、`DIR/inputs/alignment.json`（`--alignment` 指定時）、`DIR/result.json`（`archsig.reobservation/1`。`inspect --result` は `archsig.result/4` 専用のため `reobserve` 保存先は `result.json` を直接参照する）。
- 型・参照・意味検査や複数入力・問い循環の検証ではエラーを最大 50 件まで一括収集して stderr へ返し（単一ファイルの JSON / Law 構文エラーは最初の 1 件で停止）、失敗記録用の `--out` ファイルは生成しない。
- `run` の保存（write/flush/rename）だけ失敗した場合は、計算済み `archsig.summary/1` が stdout へ出たうえで stderr に `error/74` receipt が出て exit `74` となる。必ず stdout と stderr と終了コードの 3 つを確認する。
- `evidence --root --all` では、どの `origin.locations` からも `--source` からも参照されない非 `file://` URI の source は `status: "unreferenced"` となり、ローカル欠落エラーにはしない。

## 5. 終了コード体系

終了コードは finalize 時点で上から最初に該当する条件で決まる。

| exit | `status` | 意味と典型原因 |
| --- | --- | --- |
| `0` | `complete` | `check`/`digest`/`inspect`/`impact`/`tla export`/`tla ingest`/`version`/`help` 成功、`run` 全問い確定かつ反証なし、`reobserve` 現在側（`current`）全問い確定かつ反証なし（`--alignment` 候補照合も確定）、`evidence` 全一致、`law-fibers` 十分（空族含む） |
| `1` | `complete` | `run` 全問い確定かつ 1 件以上 `refuted`、`reobserve` 現在側全問い確定かつ 1 件以上 `refuted`、`evidence --all` で 1 件以上不整合（`digest_mismatch`/`missing_file`/`span_out_of_bounds`）、`law-fibers` 反例あり |
| `2` | `partial` | `run` で 1 件以上の `undetermined` を含む、または `reobserve` で現在側に `undetermined` があるか `--alignment` 候補照合に判定不能がある（欠測・適用条件外・リソース上限超過・依存ブロック）。確定済み反例は同じ出力内に保持される |
| `64` | `invalid` | CLI 引数不正、未知フラグ、問い構文エラー、問いの依存循環（`cycle`）、`reobserve --alignment` の対応不一致、既存 `--out`（`--overwrite` なし）または symlink 上書き拒否 |
| `65` | `invalid` | JSON/Law 構文エラー、型/参照エラー、`vocabulary_mismatch`、`duplicate_*`、`inconsistent_observation`、SHIGURE 変換検査エラー（`Origin.kind` 欠落・曖昧な subject 解決・結論注入等）、不正な `law-fibers` 表、`tla export` の前提不足・境界未指定・未使用/矛盾境界、`tla ingest` の不完全・不整合 TLC ログまたは対応表不整合 |
| `69` | `unsupported` | 未対応の `format` / `semantics`、`reobserve --alignment` の未対応組合せ、`tla export` の非スカラー型・未対応構文（`forall`/`match`/`let`/呼出し等）・複数引数 `law required` |
| `70` | `error` | 内部障害・再検証不整合・パニック捕捉（`details` に `panic_message` / `panic_location`） |
| `74` | `error` | ファイル読込/書込・flush・rename などの I/O 失敗、`--max-file-bytes` 超過の I/O エラー |
| `124` | `interrupted` | `--timeout` 超過（`issues[].code: "cancelled"`, `details.reason: "timeout"`） |
| `130` | `interrupted` | `SIGINT` 捕捉（計算中に得た確定済み回答は保持、未着手問いには停止理由を付与） |
| `141` | `error` | stdout/stderr の `BrokenPipe`（後段パイプによる早期終了） |
| `143` | `interrupted` | `SIGTERM` 捕捉（`SIGINT` と同様の協調停止） |

- `reobserve` の終了コードは現在側（`current`）の回答に従い、`--alignment` 候補照合に判定不能があれば `partial`/`2` となる。遷移の解消判定は終了コードと併せて `current.status` と `shigure.transitions` を確認する。
- 終了コード `0` でも `check` の `applicability: "not_applicable"`（guard=false）は「条件が適用外」であり、本体が成立した証拠には数えない。

## 6. 21 種の判定不能理由（`SilenceReason`）の読み分けと対処

SHIGURE エンジンの問いが `verdict: "undetermined"`（exit `2`）を返すとき、`answers[].reasons[]` には次の `IssueCode` と `details`（判定不能理由コード＋推奨対処案内 `hint`）が入る。

- `unobserved_dependency` → `IssueCode: "unobserved"`
- `resource_limit_exceeded` → `IssueCode: "resource_limit_exceeded"`
- その他 19 種 → `IssueCode: "unsupported_algorithm"`

| 理由コード（`SilenceReason.code`） | 原因 | 対処アクション |
| --- | --- | --- |
| `unobserved_dependency` | `observed` 座標が欠測（`missing_slots` に列挙） | `needed($id)` / `archsig inspect` で対象スロットの型・owner を確認し、実コードを読み足して ArchMap へ記録する |
| `resource_limit_exceeded` | SHIGURE 計算上限 / `BigInt` ビット長 / 多項式項数上限超過（`limit_name`, `limit`, `observed`） | `--shigure-limit <limit_name>=<値>` を引き上げるか、表示を小さいモジュールへ分割する |
| `nonlinear_point_existence_out_of_scope` | `Q_points` / `Z_points` 上の非線形多項式点存在（代数閉包では非空でも有理・整数点は決定範囲外） | 制約を線形化・有限境界化するか、`algebraic_closure` または有限体 `Fp_points(p)` 上の問いへ切り分けて評価する |
| `infinite_presentation_not_finitely_reducible` | 多数の連立関係式（無限表示）で記号簡約（Gröbner 基底計算）が有限回で停止・還元できない | 次数・有限商への仮定を追加するか、有限表示に落ちる部分問題へ分解する |
| `unsupported_coeff_ring` | 問いが要求する係数環の適用外 | Law の `domain` を対応する係数域（`Q`・`Z`・素数 `Fp(p)`）へ合わせる |
| `quotient_ideal_out_of_scope` | 既存の制約を入れた関係式集合（商環上の ideal）で帰属判定できる範囲外（ambient 零へ暗黙強化しない） | 商 ideal 関係を簡約・有界化するか、入れ子の商を別タスクへ分割する |
| `open_condition_in_interaction` | 相互作用解析で開条件（`invertible` / 不等条件）が本質的に関与する | 開条件を閉等式または有限ケース検査へ組み替えて再定式化する |
| `unbounded_search_out_of_scope` | `shigure path` の `length` 省略（`find`/`subdivide`）や `old_word_lift` の `max_length` 省略などの無界探索 | 探索長 `length` / `max_length` を明示するか、変更候補を有限域へ限定する |
| `constructible_stratification_out_of_scope` | 構成可能集合の層別・射影の次元または分岐が適用範囲外 | 層別次元を下げるか、パラメータ断面を固定して評価する |
| `finite_enumeration_out_of_scope` | 有限列挙・観測候補数・部分集合探索が有限列挙域外（上限超過時は `resource_limit_exceeded`） | 有限域の濃度を絞るか、ArchMap で追加スロットを確定する |
| `universal_ring_out_of_scope` | 全係数安定性の検査が適用外（存在型・未対応非線形等） | 具体的な係数環（`Q`・`Z`・`Fp(p)`）を明示して評価する |
| `non_noetherian_infinite_presentation` | 有限個の制約式では閉じない関係式（非 Noetherian 無限表示、例: 無限生成鎖）により有限次近似（全 Artin 試験）から局所同型を導けない | 有限生成 ideal 仮定で切り出せる範囲へ限定し、無限表示側の結論は留保する |
| `square_zero_condition_violated` | 1 次 lift に必要な平方零条件 $M^2 = 0$ または拡大準同型条件を満たさない | 高次積項を除くか、`extension` の拡大表・次数を見直す |
| `syzygy_out_of_scope` | 制約同士の依存関係族（syzygy 生成族）を線形・多項式制約から構成できる適用域外 | 対応する可換環であることを確認し、加群と生成系の定式化を見直す |
| `artin_order_out_of_scope` | Artin 試験の構成条件・適用域外（上限超過時は `resource_limit_exceeded`） | 有限次展開の前提と線形性を確認し、別ドメインへ分割する |
| `diagnostics_stratification_out_of_scope` | 診断層の構成条件・partition 適用域外（上限超過時は `resource_limit_exceeded`） | 低次元の stratum へ分解するか、不変パラメータを固定して評価する |
| `disconnected_graph_out_of_scope` | `shigure atlas` 等のグラフが非連結または単純有向グラフ条件外 | 連結成分ごとに別タスクへ分割して解析する |
| `unsupported_completion_class` | `shigure partial` で有限表でもアフィン表示でもない候補空間クラス | 有限表（`finite_table`）またはアフィン表示（`affine`）へ定式化できる範囲に絞る |
| `operator_not_uniquely_determined` | `shigure revision` の共通部分から修復作用素が一意に定まらない | 作用素を決定する原始記録を共通部分へ明示的に確定させる |
| `operator_revision_reuse_rejected` | 作用素自体が変わる改訂に対して SNF 再利用（`force_reuse = true`）を指定した | `force_reuse` を外し、通常 `run` または完全 `reobserve` で作用素から再計算する |
| `applicability_condition_not_met` | その他の適用条件未充足（通常ルールセットからの SHIGURE 向け自動変換での非線形・不等式・`if`/`match`・ガード・`Q` 域外や非リテラル引数の `rat(n,d)` 等を含む） | `--detail full` または `archsig inspect --result DIR --evidence` で `applicability[]` の不成立項目を確認し、適用可能な表現または基本チェックの問いへ切り替える |

## 7. 50 種の SHIGURE 計算上限一覧（`--shigure-limit`）

`--shigure-limit KEY=N` または `archsig.project/1` の `shigure_limits` で指定できる全 50 キーと既定値（すべて正整数、`0` は拒否）。

| カテゴリ | キー名（既定値） |
| --- | --- |
| 多項式・係数・Gröbner / Syzygy | `max_bigint_bits` (`16384`), `max_poly_terms` (`16384`), `max_buchberger_pairs` (`4096`), `max_syzygy_pairs` (`4096`), `max_lift_basis_terms` (`28`) |
| 構成可能集合・射影・商 | `max_constructible_strata` (`128`), `max_combined_strata` (`128`), `max_image_branches` (`64`), `max_image_y_pairs` (`256`), `max_quotient_branches` (`64`), `max_quotient_y_pairs` (`256`) |
| 点列挙・有理根・経路・語 lift・段階移行計画 | `max_fp_points` (`65536`), `max_enum_points` (`256`), `max_rational_root_coeff` (`1000000000`), `max_rational_root_divisors` (`4096`), `max_path_candidates` (`512`), `max_word_lift_skeletons` (`256`), `max_migration_vertices` (`16`), `max_migration_states` (`1024`), `max_treewidth_bag_tuples` (`65536`) |
| Artin・診断層・次元実現 | `max_artin_dim` (`256`), `max_diagnostic_partitions` (`128`), `max_dim_realization_vertices` (`16`) |
| 複数解釈族・観測選択・適応的修復観測 | `max_obs_realizations` (`256`), `max_obs_candidates` (`256`), `max_obs_indices` (`16`), `max_subset_steps` (`65536`), `max_adaptive_states` (`65536`), `max_pareto_scopes` (`256`) |
| 同値性・部分評価・差分再利用・競合トリアージ・可視性補完・安全スキーム・三重持ち上げ・閉被覆内部置換・有限ハンケル実現・整数障害判定 | `max_congruence_steps` (`10000`), `max_set_partitions` (`4096`), `max_completions` (`4096`), `max_revision_completions` (`4096`), `max_support_completions` (`4096`), `max_hitting_set_steps` (`50000`), `max_hitting_set_results` (`4096`), `max_mus_records` (`14`), `max_affine_mus_records` (`16`), `max_visibility_candidates` (`16`), `max_visibility_table_rows` (`1024`), `max_safe_scheme_word_length` (`16`), `max_safe_scheme_generators` (`128`), `max_fitting_minors` (`1024`), `max_nonabelian_group_search` (`65536`), `max_open_repair_cells` (`256`), `max_open_repair_scopes` (`64`), `max_hankel_words` (`512`), `max_hankel_dim` (`64`), `max_int_obs_dim` (`32`), `max_prime_factor_steps` (`65536`) |
