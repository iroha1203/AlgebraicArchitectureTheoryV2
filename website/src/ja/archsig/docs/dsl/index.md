---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "Unified DSL と入出力仕様 — ArchSig v0.6.0"
heading: "Unified DSL と入出力仕様"
eyebrow: "DOCS // UNIFIED DSL"
description: "ArchSig v0.6.0 の入出力契約：archsig.workspace、.atoms、.law（全 7 プリミティブ）、.archmap、archsig.lock、統一出力封筒 archsig.response/1、全 10 終了コード。"
order: 262
llmsLabel: "ArchSig Docs: Unified DSL & I/O (JA)"
---

ArchSig v0.6.0 では、すべての入力を単一の **統一 DSL（Unified DSL）** で記述し、全 16 コマンドの出力を単一の決定論的 JSON 封筒 **（`archsig.response/1`）** に統一しています。

## 1. 入力ファイルの 5 種別（統一 DSL ＋自動ロック）

| ファイル | 記述内容 | 管理主体 |
| --- | --- | --- |
| `archsig.workspace` | `root`、明示的な `schemas` / `laws` / `maps`、`default_snapshot`、`limit KEY = N;` 上書き | 人間 / AI（`archsig init` 生成可） |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align`（各項目の非空説明文が必須） | 人間 / AI |
| `*.law` | `law`: 7 つの直交プリミティブ（`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`） | 人間 / AI |
| `*.archmap` | `origin`, `snapshot`（`subject` / `update` / `remove` / `complete` / `candidate`）, `interpretation`, `trace` | AI（`archsig record`）/ 人間 |
| `archsig.lock` | スキーマの正規ダイジェスト、実ファイル SHA-256、0-based `byte_span start..end`、`excerpt_digest` | **CLI 自動管理のみ** |

すべての入力ファイルは UTF-8（BOM なし）です。JSON 形式の入力は syntax error（exit `65`）として拒否されます。行コメント（`// ...`）は整形時に破棄されますが、宣言直前のドキュメントコメント（`/// ...`）は `archsig fmt`・`archsig record` で冪等に保持されます。

### 厳密数値ドメインと字句ガード

- **厳密数値型**: 任意精度整数 `Z`、厳密有理数 `Q`（`3/2`。期待型が `Q` の文脈では整数リテラルも有理数として型付け）、素体 `Fp(p)`（`2 mod 7`、`p` は素数必須）。
- **拒否されるリテラル（exit `65`）**: 浮動小数点（`1.5`, `1e-3`）、`-0`、`-0/k`、`1/0`、先頭不要ゼロ（`01`）、合成数の `mod`。
- **識別子の字句分離**: 型・モジュール・コンストラクタ名は `UpperIdent`（`[A-Z]...`）、フィールド・変数・宣言・スナップショット／対象 ID は `LowerIdent`（`[a-z]...`）。
- **結論注入の型レベル禁止（exit `65`）**: `is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`, `cohomology`, `syzygy` 等の結論・診断識別子を `.atoms` / `.archmap` に含めること（`is_valid` や `type_ok_violated` 等の業務・観測名は許容）、および `fix` 指定フィールドを `allow` で書き換えることは `conclusion_injection` として拒否されます。

## 2. ワークスペース宣言（`archsig.workspace`）

```text
workspace BillingAudit {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws    ["laws/billing.law"];
  maps    ["maps/billing.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
  limit max_safe_scheme_word_length = 16;
}
```

- `root` を基準に `.archmap` 内のすべての `@ "rel/path:L1-L2"` アンカー（1-based 閉区間。絶対パスや `..` は禁止）を解決します。
- `default_snapshot` 省略時は `extends` DAG に唯一の極大スナップショットがあれば自動選択し、複数ある分岐 DAG では `ambiguous_default_snapshot`（exit `64`）で安全停止します。

## 3. スキーマ DSL（`*.atoms`）

コード実体から独立した共通語彙を非空の説明文付きで宣言します。

- **スカラ型**: `Unit`, `Bool`, `Text`, `Z`, `Q`, `Fp(p)`
- **代数的データ型**: `data` 列挙・直和型（正の自己再帰のみ許可）
- **コンテナ型**: `Option<T>`, `List<T>`, `Set<T>`, `Map<K, V>`（有限型・参照キー）、タプル `(T1, T2)`
- **構造参照**: `Ref<E>`, `Owned<E, self>` / `Owned<E, parent>`、有向辺 `arrow`（`from` / `to` 端点）

```text
schema Billing "請求ドメインの共通語彙" {
  data InvoiceStatus "請求書の状態" {
    Draft "編集可能な下書き";
    Issued "確定済みの請求書";
  }

  entity Invoice "顧客向けの請求レコード" {
    status: InvoiceStatus "現在の状態";
    subtotal: Z "割引前の小計（円）";
    discount: Z "適用済みの割引額（円）";
    total: Z "最終請求金額（円）";
  }
}
```

## 4. 設計ルール DSL（`*.law`）— 全 7 プリミティブ

すべての設計規約・公開境界・状態遷移・修復仕様・対応関係・段階移行は、次の **7 つの直交プリミティブ** に一本化されています。

| # | プリミティブ | 役割と主な句 |
| ---: | --- | --- |
| 1 | `view` | 純粋な派生式（`match`・`forall`・`exists`・算術・補助参照）。任意の `observe_cost` を付与可能 |
| 2 | `expose` | 公開境界（`reads`・`optional_reads ... cost`・`observe_cost`）。共有インターフェースと局所被覆を定義 |
| 3 | `invariant` | 設計ルール（`required` / `optional`、任意ガード `when`）。`required` は `verify` の対象かつ `solve` で常時保存 |
| 4 | `operation` | 状態遷移（`x.f' = expr;`、任意ガード `when`）。無ガード・有限制御遷移は `verify --all-words`、数値ガード遷移は `tla export` へ接続 |
| 5 | `change` | 許容変更空間（固定する `fix`、`allow x.f = expr [cost C]`、`observe_cost`、`x.f'` を使う `goal`、環単元条件 `D(g)` を表す `invertible`） |
| 6 | `correspondence` | スキーマ間・サービス間・版間・粒度間の対応関係（`map`, `lift`, `domain`, `preserve`, `translate`, `check_word`, `lift_word`, `symmetry`, `transition`, `allow_symmetry`） |
| 7 | `migration` | 段階移行仕様（`max_concurrent_changes`, `max_temporary_bridges`, `max_steps`, `bridge`, `phase`, `step`） |

```text
law BillingRules using Billing {
  expose pub_api(inv: Invoice) {
    reads inv.status, inv.total;
  }

  invariant required balance_eq(inv: Invoice) when inv.status == InvoiceStatus.Issued {
    inv.subtotal - inv.discount == inv.total
  }

  change adjust_discount(inv: Invoice, d: Z) {
    fix inv.subtotal;
    fix inv.status;
    allow inv.discount = d cost 1;
    allow inv.total = inv.subtotal - d cost 1;
  }
}
```

> **`when` ガードの厳格規律**: `when` 前提が偽の対象は `not_applicable` とし、成立にも反証にも数えません。前提が `missing` に依存する場合は本体の値に関わらず `established` へ短絡せず、ガードの欠測スロットを伴う `undetermined` を返します。

## 5. 観測データ DSL（`*.archmap`）

`.archmap` には結論やソルバ指示を書かず、次の 4 要素のみを記録します。

1. **`origin`**: `Origin.mode`（`observed` | `proposed` | `specification`）と `Origin.kind`（`static_analysis` | `runtime_observation` | `llm_candidate` | `human_adopted`）、任意の既定アンカー `@ "rel/path:L1-L2"` と `note` を宣言。
2. **`snapshot`（および `extends`）**: `subject`, `update`, `remove`, 開領域の全称網羅記録 `complete E [where field == subj]`（`forall x: E` の確定に必要）、未確認の `candidate` 代入・`candidate alias u1 == b1` を記述。
3. **`interpretation`**: 1 つのスナップショット上の複数解釈分岐（`branch`、任意パラメータと `where` 制約）。
4. **`trace`**: ブラックボックス操作の有限入出力トレース（`[step1, step2] => value;`、`plan-obs --from-trace` で最小線形モデル復元に使用）。

```text
archmap BillingObs using Billing {
  origin sa_core observed via static_analysis @ "src/invoice.rs:10-28";

  snapshot v1 by sa_core {
    subject inv1: Invoice @ "src/invoice.rs:12-20" {
      status   = InvoiceStatus.Issued;
      subtotal = 1000;
      discount = 200;
      total    = 800;
    }
    complete Invoice by sa_core @ "src/invoice.rs:10-28";
  }
}
```

## 6. 統一レスポンス封筒（`archsig.response/1`）

すべてのコマンドは成功・反証・判定不能・中断・エラーを問わず、標準出力へ 1 行の正規 JSON（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を返します（`--format pretty` で整形 JSON、`-H` / `--human` で人間向け表示）。

```json
{
  "format": "archsig.response/1",
  "semantics": "archsig/0.6.0",
  "command": "solve",
  "verdict": "refuted",
  "exit_code": 1,
  "interrupt_kind": null,
  "handle": "h_sol_9f2a4c",
  "summary": "許容変更 adjust_discount では整数解が存在しません（有理数上では可解、mod 4 で障害）",
  "findings": [
    {
      "id": "f_01",
      "kind": "obstruction",
      "severity": "blocking",
      "code": "integer_prime_power_unsolvable",
      "title": "整数修復障害（2^2 = 4 で局所非可解）",
      "detail": { "modulo": "4", "rational_solution": "-1/2", "snf_agrees": true },
      "locations": [
        {
          "path": "services/ledger/balance.rs",
          "line_start": 42,
          "line_end": 58,
          "origin_id": "sa_ledger",
          "origin_mode": "observed",
          "origin_kind": "static_analysis"
        }
      ]
    }
  ],
  "candidates": [],
  "missing_slots": [],
  "next_actions": [
    {
      "action": "ask_human",
      "gate": "review_constraints_or_scope",
      "reason": "整数制約を見直すか、許容変更に手数料調整フィールドを追加する判断が必要です"
    }
  ],
  "proof_scope": {
    "scope_kind": "exact_algebraic_model",
    "backends_used": ["snf", "integer_obstruction"],
    "source_freshness": "fresh",
    "applicability_satisfied": true,
    "bounded": false,
    "vacuously_true_empty_fiber": false,
    "reevaluation_verified": true,
    "caveat": "数学モデル上の厳密検算です。実コードへ反映後は archsig diff とテストで確認してください。"
  },
  "evidence_ref": ".archsig/evidence/h_sol_9f2a4c.json",
  "issues": []
}
```

主なフィールドの仕様:
- **`verdict`**（8 種）: `established`, `refuted`, `undetermined`, `usage`, `invalid`, `unsupported`, `error`, `interrupted`。
- **`handle` と `evidence_ref`**: 計算コマンドは決定論的ハンドル（`h_<cmd3>_<hex>`）を発行し、`.archsig/store/<handle>.json` と `.archsig/evidence/<handle>.json` へ保存します（保守・情報コマンドや開始前エラーでは `null`、`show` と `explain` は参照元のメタデータを保持）。
- **`findings[]`**: 11 種の `kind`（`violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`）、`code` ごとに fail-closed 検証される `Object` 型の `detail`、および 1-based の `locations[]`（由来付き）。
- **`candidates[]`**: `<handle>#<index>` で後続コマンドから参照可能な連番候補。
- **`missing_slots[]` と `next_actions[]`**: 欠測スロット一覧と次の一手（`run_command` / `record_observation` / `run_tla` / `adjust_limit` / `ask_human`）。
- **`proof_scope`**: `scope_kind`（`exact_algebraic_model` | `bounded_model_check` | `partial_evaluation`）、`backends_used`、`source_freshness`（`fresh` | `stale` | `unchecked`）、`applicability_satisfied`、`bounded`、`vacuously_true_empty_fiber`、`reevaluation_verified`、`caveat`。

## 7. 終了コード一覧（全 10 種）

| 終了コード | `verdict` | 意味 |
| ---: | --- | --- |
| `0` | `established` | 成立・成功 |
| `1` | `refuted` | ルール違反・競合・解なし・鮮度不一致・`fmt --check` 書式差分 |
| `2` | `undetermined` | 未観測依存・空ファイバー・適用条件外・計算上限超過 |
| `64` | `usage` | 引数／フラグ構文不正（`conflicting_flags`）、分岐 DAG での既定スナップショット曖昧 |
| `65` | `invalid` | DSL 構文・型・参照・結論注入エラー、古いハンドル、`--locked` 鮮度不一致 |
| `69` | `unsupported` | TLA+ 変換非対応型などの機能対象外 |
| `70` | `error` | I/O 失敗・排他ロック競合・内部エラー |
| `124` | `interrupted` | `--timeout` 超過（`interrupt_kind: "timeout"`） |
| `130` | `interrupted` | `SIGINT` 中断（`interrupt_kind: "SIGINT"`） |
| `143` | `interrupted` | `SIGTERM` 中断（`interrupt_kind: "SIGTERM"`） |

## 8. 人間向け出力（`-H`）と監査証跡（`evidence.json`）

`-H` / `--human` を指定すると、任意の `archsig.response/1` を共通フォーマッタ（判定バナー・要約・行番号付き検出項目・次アクション・`proof_scope`・証跡パス）で整形表示します。`archsig explain <handle> -H` は **Observed Facts & Sources**・**Applicability Checks**・**Backends & Evidence Summary**・**Re-evaluation & Verification** の 4 セクションでオフライン根拠を出力します。

詳細な計算証跡（代数的証明データ・極小衝突集合 MUS・元ルールでの独立再検算ログ）は `.archsig/evidence/<handle>.json` に保存され、`archsig show <handle> --evidence` または `--full-evidence` で全量確認できます。
