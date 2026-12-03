# 既存静的解析ツールとの連携・競合トリアージ手順

## 目次

1. [単体完結の維持と前段観測レイヤの位置づけ](#1-単体完結の維持と前段観測レイヤの位置づけ)
2. [観測の分業規律（静的解析・LLM 読解・人間採用）](#2-観測の分業規律静的解析llm-読解人間採用)
3. [言語非依存の静的解析取り込み 4 ステップ](#3-言語非依存の静的解析取り込み-4-ステップ)
4. [警告の結論注入を防ぐ原始事実への還元規則](#4-警告の結論注入を防ぐ原始事実への還元規則)
5. [複数情報源の競合保持とトリアージ標準ループ](#5-複数情報源の競合保持とトリアージ標準ループ)
6. [分割抽出時の ArchMap 組み立て規律と禁止パターン](#6-分割抽出時の-archmap-組み立て規律と禁止パターン)

---

## 1. 単体完結の維持と前段観測レイヤの位置づけ

ArchSig バイナリ本体はプログラミング言語やフレームワークに依存しない計算核であり、特定言語向けのパーサや Linter を内蔵しない。既存の静的解析ツールとの連携は、**言語非依存の取り込み方針・分業規律・競合登録手順を本手順で固定し、対象リポジトリに応じたツールの選定・実行・事実抽出を AI エージェントが担う**形で接続する。

- **前段観測レイヤ（任意・着脱可能）**: 対象プロジェクトのコンパイラ・型チェッカ・Linter・パッケージ検査 CLI・AST/LSP 等が利用できる環境では、機械確定できる事実を既存静的解析ツールから優先取得し、仕様意図や設計ルール（Law）の読解を LLM 読解で補う。
- **単体フォールバック（必須維持）**: 静的解析ツールが未導入・ビルド不能・対象外言語である環境では、前段連携を省略し、ArchSig 単体＋LLM 読解のみの標準経路（[SKILL 本体](../SKILL.md) 第 4 節）で完結させる。静的解析ツールの不在を理由に解析を中断せず、取得手段を `llm_candidate` または `human_adopted` として明示記録する。

## 2. 観測の分業規律（静的解析・LLM 読解・人間採用）

複数情報源の根拠を混線させないため、事実の性質に応じて取得手段（`Origin.kind`）と事実の区分（`Origin.mode`）を分担する。

| 情報の種別 | 主担当 | `Origin.mode` | `Origin.kind` | ArchMap での配置 |
| --- | --- | --- | --- | --- |
| 機械確定できるコード事実（公開可視性、型定義、定数・上限値、構造体/関数シグネチャ、依存グラフ・import、呼出し関係、未使用シンボル、到達不能分岐、エラー/例外送出の有無） | 既存静的解析ツール | `observed` | `static_analysis` | 確定事実 `atoms[]`（競合がある座標は `Snapshot.candidates[]` にも併存可） |
| 仕様意図、使用文脈の読解仮説、文書やコメントからの推定値、未検証の対応付け | LLM 読解 | `proposed`（または根拠文書明示時は `specification`） | `llm_candidate` | 未検証の競合候補 `Snapshot.candidates[]`（検証前に `atoms[]` の採用事実へ昇格させない） |
| 仕様書・API 文書・設計規約に明文化された要件値・ルールの根拠 | 仕様・要求文書＋人間確認 | `specification` | `human_adopted` | 設計ルール（Law）の根拠、または比較対象 snapshot / `Snapshot.candidates[]` |
| 実コード確認・レビューを経て人間が採用確定した観測事実 | 人間確認 | `observed` | `human_adopted` | 確定事実 `atoms[]`（新 snapshot として再記録） |

分業の原則:

- 既存静的解析ツールで機械的に取れる値（定数・型・可視性・依存・診断箇所の原始構造）を、LLM の目視だけで手作業転記しない。
- 一方で、静的解析ツールだけでは決まらない「何のための値か」「どの仕様を守るべきか」「テスト外のどの文脈で使われるか」は LLM 読解で補い、設計ルール（Law）の 3 根拠（仕様 / 設計規約 / 実装のふるまい）へ整理する。
- テストコード（`tests/`、`*_test.*`、`#[cfg(test)]` 等）は静的解析ツールの実行対象・抽出対象の両方から除外する。

## 3. 言語非依存の静的解析取り込み 4 ステップ

対象言語に依らず、次の 4 ステップで既存静的解析ツールの出力を ArchMap へ接続する。

### ステップ A: 対象プロジェクトに応じた既存ツールの選定と実行

ビルド設定ファイルやディレクトリ構成から、対象リポジトリで利用可能な公式・標準の静的解析ツールを選び、機械可読出力（JSON・構造化テキスト・位置情報付き診断）を優先して実行する。以下は代表例であり、これらに限定されない。

| 言語・エコシステム例 | 既存静的解析ツールと代表的な構造化出力コマンドの例 | 機械確定できる原始事実の例 |
| --- | --- | --- |
| Rust | `cargo metadata --format-version 1 --no-deps`, `cargo check --lib --message-format=json`, `cargo clippy --lib --message-format=json` | クレート依存・feature 定義・公開可視性・型/定数・コンパイラ/Linter が指す実ファイル位置と UTF-8 バイト範囲 |
| Go | `go list -json ./...`, `go vet -json ./...`, `go doc -all` | パッケージ境界・import 依存・エクスポート型/関数/定数・静的検査が指すファイルと行・列 |
| TypeScript / JavaScript | `tsc --noEmit --pretty false`, `eslint -f json` | 型シグネチャ・export 境界・import グラフ・未参照シンボルや分岐位置 |
| Python | `ruff check --output-format=json`, `mypy --show-column-numbers`, `pyright --outputjson` | 型注釈・公開シンボル・未定義/未使用参照・例外送出箇所 |
| C / C++ / Java / その他 | コンパイラ診断（`clang -fsyntax-only` / `javac`）・LSP・ビルドグラフ出力 | 公開 API・定数定義・型互換・依存関係 |

- 実行コマンド・ツール版・対象 revision（Git commit SHA 等）を `Origin.method` と `Source.revision` へ残し、再現経路を追跡可能にする。
- テストコードを含まないフラグ（例: `--lib`、テストファイル除外フィルタ）を使い、実装コードのみを観測する。

### ステップ B: ツール出力の原始事実への還元（結論注入の禁止）

静的解析ツールの出力から「警告があった」「違反している」といった結論ではなく、第 4 節の規則に従って**原始事実（数値・真偽値・列挙値・参照）**だけを抽出し、Atom 定義の型に従って ArchMap の値へ写す。

### ステップ C: ファイル SHA-256 と UTF-8 byte span の確定および鮮度照合

静的解析ツールが返したファイルパス・行番号・列番号またはバイト範囲から、対象実ファイルの全体 SHA-256 と UTF-8 byte 半開区間 `[start, end)` を確定し、`sources[]` と `origins[].locations[]` へ記録する。

- ツールが既に UTF-8 byte offset を返す場合（例: `rustc`/`clippy` の `byte_start` / `byte_end`）はそのまま利用し、行番号のみ返す場合（例: `go vet` / `go doc` / 多くの Linter）は実ファイルから UTF-8 byte 範囲を算出する。
- POSIX 環境（Python / `jq` 非依存）での SHA-256 と 1-based 行範囲 `[L1, L2]` の UTF-8 byte 半開区間 `[start, end)` の算出例:

```sh
# 1. 対象ファイル全 bytes の SHA-256 を算出
shasum -a 256 /path/to/repo/src/target_file

# 2. 1-based 行番号 L1〜L2（改行含む）の UTF-8 byte 半開区間 [start, end) を算出
LC_ALL=C awk -v l1=10 -v l2=12 '
  BEGIN { pos = 0 }
  {
    len = length($0) + 1
    if (NR == l1) start = pos
    if (NR == l2) { end = pos + len; printf "[%d, %d)\n", start, end; exit }
    pos += len
  }
' /path/to/repo/src/target_file
```

- 作成後、必ず `archsig check` と `archsig evidence --root REPO_DIR --all` を実行し、全 `sources` と全 `observed` Atom が `all_fresh: true`（exit `0`）であることを確認する。

```sh
"$cli" check --atom-definition "$work/definitions.json" --law "$work/laws.law" --archmap "$work/observation.json"
"$cli" evidence --archmap "$work/observation.json" --root "/path/to/target-repo" --all
```

### ステップ D: 競合候補の登録と `shigure_multisource` による優先度付け

静的解析ツール由来の事実（`static_analysis`）と、仕様書・LLM 読解から得た値（`specification` / `llm_candidate`）が食い違う場合は、第 5 節の手順に従って `Snapshot.candidates` へ併存させ、`archsig run --root REPO_DIR` で `shigure_multisource` を実行して競合トリアージを行う。

## 4. 警告の結論注入を防ぐ原始事実への還元規則

静的解析ツールは「問題がある」という警告を出すが、ArchSig の入力（Atom 定義・Law・ArchMap）へ判定結論そのものを注入してはならない。判定はあくまで ArchSig が設計ルール（Law）と原始事実（Atom）から計算する。

| 静的解析ツールの出力例 | 禁止（結論注入） | 正しい記録（原始事実＋Law 側の判定） |
| --- | --- | --- |
| Linter 警告「定数上限が仕様と不一致」 | `has_violation = true` / `is_mismatch = true` / `minimal_conflict_sets` 等の結論語を Atom や Law へ書く | 実装の定数値（例: `impl_limit = 3`）を `static_analysis` の Atom として記録し、仕様値（例: `spec_limit = 5`）との一致条件 `s.impl_limit = s.spec_limit` を Law に書く |
| コンパイラ/型チェッカ「公開関数が未宣言エラーを返し得る」 | `contract_broken = true` を Atom に書く | 公開可視性（`is_public = true`）・返却エラー種別数や経路フラグ等の原始事実を記録し、「公開 API の返却制約」を Law で検証する |
| 静的解析「未使用シンボル・到達不能分岐を検出」 | `dead_code_defect = true` を Atom に書く | 呼出し元件数（`caller_count = 0`）や分岐の参照有無等の原始事実を記録し、設計ルール側で到達性・公開条件を判定する |

- SHIGURE 宣言内では `minimal_conflict_sets`・`minimal_supports`・`residual_ideal`・`obstruction`・`solutions`・`empty_witness` 等の計算結論語を識別子やフィールド位置へ置くと `archsig check` で即座に拒否される（exit `65`）。
- 通常の Atom 定義・ArchMap でも、命名だけを変えた実質的な結論フラグ（例: `rule_ok`, `bug_found`）を置かない。各 field の `meaning` に「どのソース要素のどんな原始事実を測るか」を明記する。

## 5. 複数情報源の競合保持とトリアージ標準ループ

静的解析（`static_analysis`）と LLM 読解候補（`llm_candidate`）または仕様記述（`specification`）が異なる値を示したとき、AI エージェントが自分の判断で片方を黙って上書き・破棄してはならない。

### 5.1 `Snapshot.candidates` への併存登録

1. 機械確定した基準値（例: `static_analysis` で確定した他フィールド）は `atoms[]` に置く（`Origin.mode = "observed"`, `Origin.kind = "static_analysis"`）。
2. 情報源どうしで食い違う対象フィールドについては、両方の情報源からの値を別々の `Origin` で `Snapshot.candidates[]` に併存させる（同一 `(subject, field)` に異なる `origin` の候補を登録できる。`candidates[]` は `observed` snapshot 上でも `proposed` / `specification` の `origin` を参照できる）。
   - 確定事実 `atoms[]` に `static_analysis` 値を置いたうえで、`candidates[]` に `llm_candidate` 値を置く構成でも、`atoms[]` に基準フィールドを置き食い違うフィールドの両案（`static_analysis` と `llm_candidate`）を `candidates[]` へ並べる構成でもよい。後者では両候補の費用比較（`min_cost_supports`）と最小の根拠セット（`minimal_supports`）を対等に評価できる。
3. 確認コストを比較する場合は、`candidates[]` の**全候補**に非負整数または既約正分母有理数文字列の `cost` を付ける（一部だけに `cost` を付けると変換エラー exit `65` になる）。
4. 各 `Origin` には `kind` を必ず明示する（省略時は変換エラー exit `65`）。

### 5.2 競合トリアージの実行と出力の読み方

`--root REPO_DIR` を指定して `shigure_multisource` を実行すると、優先度付きの確認項目（`triage_items`）に 1-based 行範囲（`line_start` / `line_end`）が自動付与される。通常ルールセット（`reading`）上の単一 entity の線形等式 `law` であれば、明示的な `shigure multisource` 宣言なしに自動変換して実行できる（基本チェック `check` と同一 `run` で混在実行可能）。

```sh
"$cli" run \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation.json" \
  --root "/path/to/target-repo" \
  --ask 'tri=shigure_multisource(PolicyContract,snapshot=v1,bind.Policy=@v1/policy1)' \
  --format human \
  --out "$work/run-triage"
```

出力の確認ポイント:

- `status`: 情報源間に矛盾がある場合は `refuted`（exit `1`）、全情報源が整合している場合は `established`（exit `0`）。
- `multisource.all_sources_consistent`: 全情報源の同時整合の真偽。2 源ずつ整合しても 3 源以上で矛盾する高次矛盾は `minimal_conflict_sets` に包含極小集合として列挙される。
- `multisource.support_goal.minimal_supports` / `min_cost_supports`: 設計ルールを満たすために採用し得る最小の根拠セットと最小費用の候補組合せ。
- `multisource.triage_items[]`: 確認優先度（`high_llm_candidate` → `medium_conflict` → `low_unverified`）、`kind`（`conflict_set` / `support_candidate` / `insufficient_candidates`）、`origin_kinds`、および `--root` で解決された `locations[].{path, line_start, line_end}`。

### 5.3 実コード・人間確認後の再記録と再検証（`reobserve`）

トリアージ結果に従って実コードと仕様を確認し、誤っていた `llm_candidate` を却下して正しい事実を採用確定したら、旧 snapshot を上書きせず新しい snapshot（または `base` 差分 snapshot、新 revision）として記録し直し、`archsig reobserve` で競合の解消を確認する。

```sh
"$cli" reobserve \
  --before-archmap "$work/observation.json" \
  --before-ask 'tri=shigure_multisource(PolicyContract,snapshot=v1,bind.Policy=@v1/policy1)' \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-resolved.json" \
  --ask 'tri=shigure_multisource(PolicyContract,snapshot=v2,bind.Policy=@v2/policy1)' \
  --out "$work/reobserve-triage"
```

## 6. 分割抽出時の ArchMap 組み立て規律と禁止パターン

静的解析ツールからの抽出と LLM 読解を別工程で進めて 1 つの ArchMap へ統合する際は、次を厳守する。

- **ID と参照の名前空間分離**: `sources[].id`・`origins[].id`・`atoms[].id`・`candidates[].id` には取得手段が判別できる接頭辞（例: `o_static_*`, `o_llm_*`, `o_spec_*`, `a_static_*`, `c_llm_*`）を付け、統合時の ID 衝突を防ぐ。
- **同一 `(subject, field)` の衝突は `candidates[]` へ逃がす**: `atoms[]` は同一 `(subject, field)` の重複を許さない（`duplicate_fact`）。静的解析と LLM 読解が同じスロットへ異なる値を出した場合は、`atoms[]` に 2 件入れず（かつ黙って片方を捨てず）`Snapshot.candidates[]` へ併存登録する。
- **差分 snapshot（`base`）による段階追記**: 静的解析で機械確定したベース snapshot（例: `v1_static`）を基準とし、LLM 読解の候補や人間確認後の修正を `base: "v1_static"` の差分 snapshot（`atoms.put` / `candidates.put` / `candidates.remove`）として重ねることで、手作業の巨大 JSON 編集による破壊を防げる。

禁止パターン（チェックリスト）:

- 静的解析ツールの警告テキストや「違反フラグ」をそのまま Atom 値や Law 識別子へ注入すること。
- 静的解析と LLM 読解が食い違った際に、根拠や競合の痕跡を消して片方で上書きすること。
- `Origin.kind` を省略したまま SHIGURE 問いへ渡すこと、または未検証の `llm_candidate` を `human_adopted` へ無断昇格させること。
- `Snapshot.candidates` の一部だけに `cost` を付けること。
- テストコード由来の事実や実行時計測値を `observed` 実装事実へ混ぜること。
- `evidence --root REPO_DIR --all` で鮮度一致を確認しないまま、手計算や古い行番号を引用根拠として残すこと。
