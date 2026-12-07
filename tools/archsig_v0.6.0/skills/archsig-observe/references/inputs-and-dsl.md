# 統一入力スキーマと DSL リファレンス

## 目次

1. [ファイル種別と三層分離](#1-ファイル種別と三層分離)
2. [共通字句規則と厳密型システム](#2-共通字句規則と厳密型システム)
3. [ワークスペース定義（`archsig.workspace`）と `archsig.lock`](#3-ワークスペース定義archsigworkspaceと-archsiglock)
4. [Schema DSL（`*.atoms`）](#4-schema-dslatoms)
5. [Observation DSL（`*.archmap`）と由来 3 分離](#5-observation-dslarchmapと由来-3-分離)
6. [統一 Law DSL（`*.law`）の 7 プリミティブ](#6-統一-law-dsl-lawの-7-プリミティブ)
7. [結論注入禁止・`archsig fmt`・負例ルール](#7-結論注入禁止archsig-fmt負例ルール)

---

## 1. ファイル種別と三層分離

ArchSig v0.6.0 は JSON 入力を完全に廃止し、すべて同一の字句・型規則に従う統一 DSL を用いる。

| ファイル | 役割 | 作者 | 含めてはならないもの |
| --- | --- | --- | --- |
| `archsig.workspace` | ルート・入力ファイル一覧・既定スナップショット・既定計算上限 | 人間 / AI（`init`） | 観測値、SHA-256、結論 |
| `*.atoms` | 共通語彙・型・説明文字列・所有・アラインメント | 人間 / AI | 観測値、ルール判定、digest |
| `*.law` | 7 プリミティブ（設計ルール・境界・操作・変更・対応・移行） | 人間 / AI | 特定スナップショットの実測値、結論、行列直接記述 |
| `*.archmap` | 由来付き原始事実、`candidate`、`interpretation`、`trace` | AI（`record`）/ 人間 | 確認コスト、結論フラグ、SHA-256、byte offset |
| `archsig.lock` | 語彙 canonical digest・実ファイル SHA-256・`byte_span` | **CLI 自動管理のみ** | 手動編集 |

---

## 2. 共通字句規則と厳密型システム

- **UTF-8（BOM なし）**: 不可視制御文字・双方向制御文字・ゼロ幅文字は禁止。コメントは行コメント `//` とドキュメントコメント `///` のみ。
- **識別子の大小分離**:
  - `UpperIdent` (`[A-Z][A-Za-z0-9_]*`): `schema`, `law`, `archmap`, `workspace`, `entity`, `arrow`, `data`, コンストラクタ名。
  - `LowerIdent` (`[a-z][A-Za-z0-9_]*`): フィールド名、変数名、宣言名、`snapshot`, `subject`, `origin`, `interpretation`, `branch`, `trace`。
- **厳密数値リテラル（浮動小数点禁止）**:
  - `Z`: 任意精度整数（`0`, `-42`）。`-0` はエラー（exit `65`）。
  - `Q`: 厳密有理数（`3/2`, `-5/4`）。整数リテラルは `Q` 期待文脈で自動的に `n/1 : Q` として型付けされる。`1.5` のような浮動小数点・`1/0`・一般変数除算 `/` は禁止（exit `65`）。
  - `Fp(p)`: 素数 `p >= 2` の有限体（`2 mod 7`）。合成数法（例: `2 mod 4`）はエラー（exit `65`）。
  - 変数・式どうしの `Z` / `Q` / `Fp(p)` 間の暗黙型昇格は禁止。
- **複合型**: `Unit`, `Bool`, `Text`, `Ref<E>`, `Owned<E, owner>`, タプル `(T0, T1)`, `List<T>`, `Set<T>`, `Option<T>`, `Map<K, V>`, `Fn<(Args) -> Ret>`。

---

## 3. ワークスペース定義（`archsig.workspace`）と `archsig.lock`

```archsig
workspace BillingAudit {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
}
```

- `--snapshot` 省略時は `default_snapshot`、それも未設定なら `extends` DAG の唯一の極大スナップショットを使う（分岐 DAG で極大が複数ある場合は `ambiguous_default_snapshot` exit `64`）。
- `.archmap` では `@ "rel/path:L1-L2"` の 1-based 行範囲アンカーだけを書き、`byte_span start..end` と `excerpt_digest`・語彙 digest は `archsig lock` / `archsig record` が `archsig.lock` へ分離管理する。

---

## 4. Schema DSL（`*.atoms`）

```archsig
schema Billing version 1 {
  entity Invoice "請求レコード" {
    status: InvoiceStatus "ライフサイクル状態";
    subtotal: Q "割引前金額";
    discount: Q "割引額";
    discount_cap: Q "割引上限";
    total: Q "確定請求額";
  }

  data InvoiceStatus "請求状態" {
    Draft "下書き";
    Confirmed "確定";
    Cancelled "取消";
  }
}
```

- すべての `entity` フィールド・`data` コンストラクタ・`align` 宣言には非空の説明文字列が必要。
- 単段所有は `entity Child owned by parent: Root` と `Owned<Child, self|parent>`、遷移辺は `arrow E owned by parent: Root { from: ...; to: ...; }` で表す。

---

## 5. Observation DSL（`*.archmap`）と由来 3 分離

```archsig
archmap BillingObs using Billing {
  origin o_sa observed via static_analysis @ "src/invoice.rs:1-3";
  origin o_llm proposed via llm_candidate @ "src/wrapper.rs:5-8" note "仮説値";

  snapshot v1 by o_sa {
    subject inv1: Invoice {
      status = InvoiceStatus.Confirmed;
      subtotal = 1000;
      total = 800;
    }
    candidate inv1.discount = 200 by o_sa;
    candidate inv1.discount = 300 by o_llm;
  }

  snapshot v2 extends v1 by o_sa {
    update inv1 {
      discount = 200;
    }
  }
}
```

- **事実の区分（`mode`）と継承規則**:
  - `observed`: 実コードの `@ "rel/path..."` アンカーが必須。`observed` スナップショットは `observed` だけを `extends` でき、`proposed` の確定値を混ぜるとエラー（exit `65`）。
  - `proposed`: 未検証の仮説や TLA+ 還流向け。`observed` を `extends` して差分表現できる。
  - `specification`: 仕様書由来の固定記述。
- **取得手段（`via`）**: `static_analysis`（実ツール実行結果のみ）, `runtime_observation`, `llm_candidate`（エージェント直接読解は常にこれ）, `human_adopted`（人間承認後のみ）。
- **未観測・不在・零の分離**: 省略または `missing` は未観測（`missing_slots`）、`Option` の空値は `none`、`0` / `false` / `[]` / `{}` は観測済みの確定値。
- **`extends` における候補解消**: `v2 extends v1` で `update` により確定値を与えたフィールドの継承 `candidate` は解決済みとして自動除外される。値確定なしで候補だけ取り消すには `remove candidate inv1.discount;` を使う。
- **高度な観測要素**: 別名候補 `candidate alias s1 == s2 by o;`, 複数解釈分岐 `interpretation id on snap { branch b1(p: Q) where ... by o { ... } }`, 操作入出力表 `trace id on Entity observing Type by o { [] => ...; [op(1)] => ...; }`。

---

## 6. 統一 Law DSL（`*.law`）の 7 プリミティブ

Law モジュールは必ず 7 つの直交プリミティブのいずれかで宣言する。

| プリミティブ | 構文要点 | 用途 |
| --- | --- | --- |
| `view` | `view f(x: E): T observe_cost C = expr;` | 純粋な派生量（`rem(e, m)` 整数剰余観測含む） |
| `expose` | `expose name(x: E) { reads ...; optional_reads ... cost C; observe_cost ... = C; }` | 局所公開境界・追加公開候補・確認費用・閉被覆パッチ |
| `invariant` | `invariant required\|optional r(x: E, ...) when g { pred }` | 保存制約・適用前提 `when`・将来要求引数 |
| `operation` | `operation op(x: E, ...) [when g] { x.f' = expr; }` | 無ガード全域多項式操作（`--all-words`）または条件付き遷移（`tla export`） |
| `change` | `change ch(x: E, d: T) [cost C] { fix ...; allow x.f = expr [cost C]; observe_cost ...; goal ...; invertible ...; }` | 修復・パラメータ調整の許容空間と目標条件 |
| `correspondence` | `correspondence c(a: E1 -> b: E2) { map ... -> ...; lift ...; domain ...; preserve ...; translate ...; check_word ...; lift_word ... max_length N; symmetry ...; }` | サービス・言語・版・解像度間の対応・対称性・語翻訳 |
| `migration` | `migration m(x: E) { max_concurrent_changes N; max_temporary_bridges N; max_steps N; bridge ...; phase ...; step ... from p1 to p2 via ... changes [...] cost C width W after ...; }` | 段階移行の状態グラフ・一時橋・同時幅・木分解最適計画 |

- 比較等号は常に `==`、代入・定義は `=`。
- `all required invariant` は `change` の `fix` 記述の有無に関わらず常時保存制約として強制される。
- `change` 内の `goal` / `invertible` では変更後値を `x.f'`、変更前値を `x.f` で区別する。

---

## 7. 結論注入禁止・`archsig fmt`・負例ルール

- **結論注入禁止**: `.atoms` / `.archmap` の識別子に `residual_ideal`, `empty_witness`, `obstruction`, `syzygy`, `cohomology`, `cech_defect`, `invalidation_cone`, `minimal_conflict_sets`, `minimal_supports`, `law_holds`, `verdict`, `proof_scope` および `is_`/`has_` + `violation`/`mismatch`/`repairable`/`obstruction`/`refuted`/`established`/`undetermined`/`satisfied`/`valid`/`invalid` は禁止（`conclusion_injection` exit `65`）。`fix` 対象を `allow` で変更対象にすることも禁止。
- **`archsig fmt`**: 2 スペースインデント、行末空白なし、LF 改行、有理数既約化、`Fp(p)` の `0..p-1` 正規化を適用し、`fmt --check` で CI 検証できる。
