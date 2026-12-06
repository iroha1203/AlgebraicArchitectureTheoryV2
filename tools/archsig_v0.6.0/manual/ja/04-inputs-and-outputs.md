# 第 4 章: 入出力の仕組みと読み方

この章では、ArchSig の 3 つの基本入力（Atom 定義・ArchMap・Law DSL）、プロジェクトマニフェスト、および出力形式・終了コード・結果ファイルの読み方を説明します。

---

## 4.1 共通ルール

- **共通仕様版（`semantics`）**: 全入力で `"archsig/0.6.0"` を一致させます。
- **JSON の厳格規約**: UTF-8（BOM なし）、重複キー禁止、未知フィールド禁止、`null` 禁止、ネスト深度上限 `256`、既定の読込上限 `64 MiB`（`--max-file-bytes` で調整可能）。
- **識別子**:
  - 一般 ID（`Id`）: `[A-Za-z][A-Za-z0-9_.-]*`
  - Law 内の名前（`Name`）: `[A-Za-z][A-Za-z0-9_]*`、`QName` は `.` 区切り
  - Digest: `sha256:` ＋小文字 16 進 64 桁

---

## 4.2 入力 1: Atom 定義（`archsig.atom-definition/1`）

**Atom 定義**は「コードから何をどの型・意味で観測するか」を宣言する共通スキーマです。観測値は含めません。

```json
{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "OperationModel",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "OperationModel.Branch",
          "meaning": "入力条件で分けた操作の静的な制御経路。",
          "parameters": [],
          "fields": [
            { "name": "conditionHolds", "type": "Bool", "meaning": "入力条件が成立するか。" },
            { "name": "updateReached", "type": "Bool", "meaning": "制御が更新処理へ到達するか。" },
            { "name": "returnsNormally", "type": "Bool", "meaning": "正常 return で終了するか。" }
          ],
          "alignments": []
        }
      ]
    }
  ]
}
```

### 宣言の種類（`kind`）

| `kind` | 役割 |
| --- | --- |
| `entity` | 観測対象となる構造単位（モジュール、操作経路、状態、設定など）。必要なら親となる root entity を指す `owner` フィールドを 1 段だけ持てます。 |
| `arrow` | 同じ `owner` に属する 2 つの entity 間の有向関係（遷移・依存など）。`from` と `to` を持ちます。 |
| `correspondence` | 2 つの構造間の対応写像（`from`, `to` と `Map` フィールド）。異なる型同士のフィールド対応は `alignments` で宣言します。 |
| `data` | 代数的データ型（コンストラクタ列挙）。正の自己再帰のみ許可されます。 |

### 主な型と JSON 表現

| Atom 定義の型 | Law DSL の型 | ArchMap の JSON 表現 |
| --- | --- | --- |
| `"Unit"`, `"Bool"`, `"Text"` | `Unit`, `Bool`, `Text` | `[]`, `true`/`false`, `"text"` |
| `"Z"`（整数） | `Z` | `"-12"`（文字列、`"-0"` は禁止） |
| `"Q"`（有理数） | `Q` | `["-2", "3"]`（既約・正分母の文字列ペア） |
| `["Fp", "p"]`（素体） | `Fp(p)` | `"0"` .. `"p-1"` |
| `["Ref", "N.E"]` | `N.E` | `["snapshot_id", "subject_id"]` |
| `["Owned", "N.E", "owner"]` | `N.E[owner]` | 宣言メタデータ用。値は同じ `owner` に属する `Ref` |
| `["Tuple", T, U]` / `["List", T]` / `["Set", T]` | `(T, U)` / `List<T>` / `Set<T>` | JSON 配列（`Set` は重複禁止） |
| `["Option", T]` | `Option<T>` | `{"none": true}` または `{"some": 値}` |
| `["Data", "N.D"]` | `N.D` | `{"tag": "Ctor", "args": [...]}` |
| `["Map", E, F]` | `Map<E, F>` | `[[keyRef, valRef], ...]` |
| `["Term", [T, ...], U]` | `Term<(T, ...) -> U>` | `{"params": ["x"], "body": "x + 1"}`（純粋閉式） |

### スキーマ digest の固定

Atom 定義を作成・改訂したら、`archsig digest` で canonical SHA-256 digest を計算し、Law の `use vocabulary` と ArchMap の `vocabularies` に同じ `version` と `digest` を設定します。語彙の中身（`meaning` や依存を含む）が変わったら、必ず `version` を上げて digest を再計算します。

---

## 4.3 入力 2: ArchMap（`archsig.archmap/2`）

**ArchMap** は、Atom 定義の語彙に従って観測した原始事実（`atoms`）と、未確認の競合候補（`candidates`）をソース参照・根拠付きで保持する JSON ファイルです。

```json
{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "namespace": "WorkflowModel",
      "version": "1",
      "digest": "sha256:..."
    }
  ],
  "sources": [
    {
      "id": "src_main",
      "uri": "file://sample_source.txt",
      "revision": "rev-1",
      "digest": "sha256:..."
    }
  ],
  "origins": [
    {
      "id": "o_static",
      "mode": "observed",
      "kind": "static_analysis",
      "method": "cargo clippy / AST inspection",
      "locations": [
        { "source": "src_main", "path": "sample_source.txt", "span": [0, 42] }
      ]
    }
  ],
  "snapshots": [
    {
      "id": "v1",
      "origin": "o_static",
      "subjects": [
        { "id": "acc1", "type": "WorkflowModel.Ledger", "origin": "o_static" }
      ],
      "atoms": [
        {
          "id": "a_bal",
          "subject": "acc1",
          "field": "WorkflowModel.Ledger.balance",
          "value": ["10", "1"],
          "origin": "o_static"
        }
      ]
    }
  ]
}
```

### 押さえておくべき 5 つの規則

1. **ソース位置は UTF-8 バイト範囲**: `Source.digest` はファイル全バイトの SHA-256、`Location.path` はリポジトリルート相対の `/` 区切り、`span` は UTF-8 **byte** の半開区間 `[start, end)`（行番号ではありません）です。
2. **事実の区分（`Origin.mode`）と取得手段（`Origin.kind`）**:
   - `mode` が `"observed"` の場合は、実装ファイルへの `locations` が 1 件以上必須です。`"proposed"` / `"specification"` で `locations` が空のときは `note` が必須です。
   - snapshot と配下の `subjects` / `atoms` は同じ `Origin.mode` で揃えます。
   - SHIGURE の問いが参照する `Origin` には、`kind`（`static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted`）の明示が必須です（省略すると exit `65`）。
3. **未観測と 0 / 空の厳格な区別**: 値がまだ確認できていないフィールドは `atoms` に書かずに省略します。`0` や `false`、`[]` で仮埋めしてはなりません。
4. **複数情報源の競合候補（`Snapshot.candidates`）**:
   - 確定事実 `atoms[]` では同一 `(subject, field)` の重複は禁止です。
   - 情報源ごとに値が食い違う場合は、`Snapshot.candidates[]` に異なる `origin` で併存させます。`candidates[]` は `observed` snapshot 上でも `proposed` や `specification` の `origin` を参照できます。
   - 確認コスト比較を行う場合、`cost`（非負整数または既約正分母有理数文字列 `"p/q"`）は候補全員に付けるか全員省略します（一部のみ指定はエラー）。
5. **差分 snapshot（`base`）**: 既存 snapshot を継承し、`subjects` / `atoms` / `candidates` の `put`（追加・置換）と `remove`（削除）だけで段階的に更新できます。コード変更前後の比較でも旧 snapshot を壊さずに新 snapshot を作れます。

---

## 4.4 入力 3: Law DSL（`archsig.law/2`）

**Law** は、Atom 定義の語彙を参照して「読み取り・必須ルール・任意ルール・局所公開・許容変更・SHIGURE 宣言」を記述するテキスト DSL です。ルールをまとめる名前空間単位を **ルールセット（`reading`）** と呼びます。

```text
law "archsig.law/2" semantics "archsig/0.6.0";

reading Workflow {
  use vocabulary WorkflowModel version "1" digest "sha256:...";

  view total(s: Ledger): Q = s.balance + s.reserve;

  law required balanced(s: Ledger): s.balance + s.reserve = 0;
  law optional zeroPending(s: Ledger): s.pending = 0;

  local pub(s: Ledger) reads s.balance, s.reserve;

  change adjust(s: Ledger, d: Q) = s with {
    balance = s.balance + d,
    reserve = s.reserve - d
  };
}
```

### 主な構成要素

| キーワード | 役割 |
| --- | --- |
| `reading <Name>` | ルールセット（再利用可能な名前空間単位）。`use Other as O;` で別ルールセットを参照可能（循環参照は禁止）。 |
| `use vocabulary ...` | 使用する Atom 定義の名前空間・版・SHA-256 digest を固定。 |
| `view` | 観測値から純粋な導出値を計算する型付きの読み取り定義。 |
| `law required` | 必ず満たすべきルール（仕様・要件・規約など）。`when <条件>:` で適用前提（ガード）を付けられます（省略時は `true`）。 |
| `law optional` | 推奨条件・確認用の追加仮説。必須ルールと分けて評価できます。 |
| `local ... reads ...` | 局所的に公開・観測できる情報の範囲を宣言します。 |
| `change` | 許容される変更操作。第 1 引数が変更対象の entity、残りが変更パラメータです。`with` で `owner`・参照・`Map`・subject 構成は変更できません。 |
| `relation` | 操作や経路の間の関係（可換性など）を宣言します。 |
| `shigure <種別> <Name>` | SHIGURE エンジン専用の高度な宣言（全 28 種: `presentation`, `comparison`, `change_spec`, `eval_condition`, `task`, `diagram`, `path`, `transfer`, `family`, `robustness`, `chevalley`, `observations`, `occurrence`, `partial`, `revision`, `multisource`, `visibility`, `lift`, `artin`, `diagnostics`, `atlas`, `repair_obs`, `migration_plan`, `safe_scheme`, `multi_lift`, `open_repair`, `hankel_realization`, `integer_obstruction`）。通常の宣言と同じ `reading` 内に共存できます。 |

### 通常ルールセットからの SHIGURE 向け自動変換

多項式・アフィン領域に収まる通常の `reading`（`law required`・スカラー `view`・`change`）であれば、明示的な `shigure ...` 宣言を書かなくても、次の 5 つの SHIGURE 問いへ直接渡せます。

- `shigure_preservation` / `shigure_solve` / `shigure_interaction`（`Reading.Change` または `change` が 1 件の `Reading` を指定）
- `shigure_revision` / `shigure_multisource`（`Reading` を指定）

ガード付き `change`/`law`、不等式（`<`/`<=`/`>`/`>=`）、`if`/`match`、量化、非スカラー域（および `Q` 以外の域・非リテラル引数・`d <= 0` での `rat(n, d)`）など自動変換の適用外構文を含む場合は、暗黙近似せず `undetermined`（`applicability_condition_not_met`）を返します（スカラー域が `Q` で整数リテラル引数かつ `d > 0` の `rat(n, d)` は全 5 問いで厳密計算できます）。

---

## 4.5 プロジェクトマニフェスト（`archsig.project/1`）と `--ask-file`

同じ対象へ何度もコマンドを実行する場合は、`archsig.project/1` マニフェストを作成して `--project FILE` で渡せます（暗黙のファイル探索は行わず、常に明示指定します）。CLI で個別に指定したフラグはマニフェストより優先されます。

```json
{
  "format": "archsig.project/1",
  "semantics": "archsig/0.6.0",
  "atom_definitions": ["workflow.atoms.json"],
  "law": "workflow.law",
  "archmap": "workflow.archmap.json",
  "asks": [
    "tot=evaluate(Workflow.total,bind.s=@v1/acc1)",
    "bal=check(Workflow.balanced,bind.s=@v1/acc1)"
  ],
  "max_file_bytes": 67108864,
  "shigure_limits": {
    "max_buchberger_pairs": 4096
  }
}
```

- パスはマニフェストファイル所在ディレクトリ基準の相対パスまたは絶対パスで解決されます。
- 問いが多い場合は、1 行 1 問い（空行と `#` コメント行を無視）で書いたファイルを `--ask-file PATH`（標準入力からは `--ask-file -`）で渡せます。

---

## 4.6 出力の読み方と終了コード

### 標準出力・標準エラー出力の分離

- **標準出力（stdout）**: 正常結果・数学的反証（`refuted`）・判定不能（`undetermined`）の機械可読 JSON（既定）または整形表示。
- **標準エラー出力（stderr）**: 入力不正・I/O 障害・タイムアウトなどの実行失敗レシート（`archsig.receipt/1`）、および `--verbose` / `--progress` の進捗ログ。
- 型・参照・意味検査や複数入力（複数 `--atom-definition` / `--ask` 等）の検証エラーは最大 50 件まで一括収集して返却されます（単一ファイルの JSON・Law 構文エラーは先頭 1 件で停止）。失敗時に中途半端な `--out` ファイルは作られません。

### 表示形式と詳細度

| オプション | 値 | 使い分け |
| --- | --- | --- |
| `--format` | `json`（既定） / `pretty` / `human` | 機械処理には `json`、人間が確認するときはスニペット・提案付きの `human` または `pretty`。 |
| `--detail` | `concise`（SHIGURE stdout の既定） / `full` | 既定の `concise` は結論と代表反例に要約します（省略した項目は `omitted_fields` に明示）。全量証拠を標準出力で読むときは `--detail full`、保存時は `--out DIR`（常に全量保存）。 |

### 保存ディレクトリ（`--out DIR`）の構成

`check` / `run` に `--out DIR` を指定すると、次が生成されます（既定では既存ディレクトリを上書きせず、上書きするには `--overwrite` を明示します）。

```text
DIR/
├── result.json               # 全量結果（archsig.result/4）
└── inputs/
    ├── definitions/0.json    # 入力 Atom 定義のコピー（連番）
    ├── law.law               # 入力 Law のコピー
    └── archmap.json          # 入力 ArchMap のコピー
```

保存済み結果の確認には `archsig inspect --result DIR [--answer ID] [--evidence]` を使います。なお、`reobserve` の保存結果は `archsig.reobservation/1` 形式のため、`DIR/result.json` を直接確認します。

### 終了コード一覧

| 終了コード | `status` | 意味 |
| --- | --- | --- |
| `0` | `complete` | 検証成功／全問い確定かつ反証なし／`evidence` 全一致／`law-fibers` 十分 |
| `1` | `complete` | 全問い確定かつ 1 件以上 `refuted`／`evidence --all` で鮮度不整合あり／`law-fibers` 反例あり |
| `2` | `partial` | 1 件以上の `undetermined` を含む（確定済みの反証・成立も同じ出力内に保持） |
| `64` | `invalid` | CLI 引数不正、未知フラグ、問い構文エラー、問い循環（`cycle`）、既存 `--out` 上書き拒否 |
| `65` | `invalid` | JSON / Law 構文エラー、型・参照・digest 不一致、重複事実、`Origin.kind` 欠落、結論注入、不整合な TLC ログ |
| `69` | `unsupported` | 未対応の `format` / `semantics`、`tla export` の非スカラー型・未対応構文など |
| `70` | `error` | 内部エラー・検算不整合 |
| `74` | `error` | ファイル読込・書込などの I/O エラー、`--max-file-bytes` 超過 |
| `124` | `interrupted` | `--timeout` 超過（`details.reason: "timeout"`） |
| `130` / `143` | `interrupted` | `SIGINT` / `SIGTERM` による協調中断（計算済みの回答は保持） |
| `141` | `error` | パイプ先終了による `BrokenPipe` |

### 結果を読むときの 3 つの注意点

1. **終了コードだけで判断しない**: 各回答の `status`、`reasons`、`counterexamples` を必ず確認します。
2. **`applicability: "not_applicable"` を成立と取り違えない**: `law required ... when <ガード>` のガードが偽のとき、終了コードは `0` でも `applicability` が `"not_applicable"` になります。これは「前提条件が適用外だった」という意味であり、本体ルールが検証できた証拠ではありません。
3. **保存失敗（exit `74`）に注意する**: `run` の計算自体は成功し `--out` の書込だけ失敗した場合、標準出力に計算サマリ、標準エラー出力に exit `74` のレシートが出ます。自動化スクリプトでは終了コードと stderr を必ず監視してください。

---

前章: [第 3 章: 同梱 SKILL（`archsig-observe`）ガイド](03-bundled-skill.md) | [目次](README.md) | 次章: [第 5 章: 実践利用ケース集](05-use-cases.md)
