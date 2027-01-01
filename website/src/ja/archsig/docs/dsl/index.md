---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "Unified DSL と入出力仕様 — ArchSig v0.6.1"
heading: "Unified DSL と入出力仕様"
eyebrow: "DOCS // UNIFIED DSL"
description: "ArchSig v0.6.1（v0.6.x 系列・semantics archsig/0.6.0）の入出力契約：archsig.workspace、.atoms、.law（全 7 プリミティブ）、.archmap、archsig.lock、統一出力封筒 archsig.response/1、全 10 終了コード。"
order: 262
llmsLabel: "ArchSig Docs: Unified DSL & I/O (JA)"
---

> **このページでわかること**: ArchSig が使う 5 種類の入力ファイル（全 7 つの Law プリミティブと厳密な数値型を含む）の書き方と、全 16 コマンド共通の出力形式がわかります。`archsig.response/1` の各フィールドや終了コード、`-H` 表示・証跡ファイルの確認方法もここで引けます。

ArchSig v0.6.1 では、すべての入力を 1 つの **統一 DSL（Unified DSL）** で書き、全 16 コマンドの出力を 1 つの決定論的な JSON 形式 **（`archsig.response/1`・プロトコル `semantics: "archsig/0.6.0"`、`v0.6.x` 系列で互換維持）** に揃えています。

## 1. 入力ファイルの 5 つの役割

| ファイル | 書く内容 | 管理する人・ツール |
| --- | --- | --- |
| `archsig.workspace` | リポジトリの `root`、読み込む `schemas` / `laws` / `maps` の一覧、任意の `default_snapshot`、`limit KEY = N;` の上書き | 人間 / AI（`archsig init` で生成可） |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align`（すべての項目に空でない説明文が必須） | 人間 / AI |
| `*.law` | `law`: 7 つの直交プリミティブ（`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`） | 人間 / AI |
| `*.archmap` | `origin`, `snapshot`（`subject` / `update` / `remove` / `complete` / `candidate`）, `interpretation`, `trace` | 外部の観測者（静的解析・実行ログ・AI の `archsig record`・人間） |
| `archsig.lock` | スキーマの正規ダイジェスト、実ファイル SHA-256、0-based の `byte_span start..end`、`excerpt_digest` | **CLI が自動管理（手編集しない）** |

入力ファイルはすべて UTF-8（BOM なし）です。旧来の JSON 形式は syntax error（exit `65`）として拒否されます。通常の行コメント（`// ...`）は整形時に取り除かれますが、宣言の直前に書いたドキュメントコメント（`/// ...`）は `archsig fmt` や `archsig record` でもそのまま残ります。

### 厳密な数値型と命名・禁止・上書き保護ルール

- **扱える数値型**: 任意精度の整数 `Z`、厳密な分数 `Q`（`3/2`。`Q` が期待される場所では整数リテラルもそのまま書けます）、素体 `Fp(p)`（`2 mod 7`、`p` は素数のみ）。
- **エラーになる数値（exit `65`）**: 浮動小数点（`1.5`, `1e-3`）、`-0`、`-0/k`、`1/0`、先頭の不要なゼロ（`01`）、素数でない `mod`（巨大な合成数 `Fp` の DoS 入力も即拒否）。
- **大文字・小文字のルール**: 型・モジュール・コンストラクタ名は大文字始まり（`UpperIdent`: `[A-Z]...`）。フィールド・変数・宣言・スナップショット／対象 ID は小文字始まり（`LowerIdent`: `[a-z]...`）。
- **結論の先回り入力を禁止（exit `65`）**: `is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`, `cohomology`, `syzygy` のような判定・診断用の名前は `.atoms` / `.archmap` で使えません（`is_valid` や `type_ok_violated` のような通常の業務・観測名は使えます）。また、`fix` で固定したフィールドを `allow` で書き換える記述も `conclusion_injection` として拒否されます。
- **同一スナップショット重複・異由来上書きの禁止（exit `65`）**: 同一 `subject`/`update` 内の重複フィールド代入（`duplicate_field_assignment`）、および同一スナップショットで `static_analysis` / `human_adopted` の確定スロットを矛盾する `llm_candidate` で上書きする操作（`cross_origin_overwrite_blocked`）は安全停止します。食い違いは `--candidate`（有限列挙・有限 `Text` 候補含む）で記録し、`triage` / `triage --compare` と `record --adopt` で収束します。

## 2. ワークスペース設定（`archsig.workspace`）

```text
workspace DeployGuard {
  root ".";
  schemas ["schemas/deploy.atoms"];
  laws    ["laws/deploy.law"];
  maps    ["maps/deploy.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
  limit max_safe_scheme_word_length = 16;
}
```

- `root` を基準に、`.archmap` 内の `@ "rel/path:L1-L2"` アンカー（1-based で両端を含む行範囲。絶対パスと `..` は禁止）を解決します。
- `default_snapshot` を省略した場合、`extends` の履歴に最新の先端が 1 つだけあればそれを自動で選びます。枝分かれして先端が複数あるときは `ambiguous_default_snapshot`（exit `64`）で安全に止まります。

## 3. スキーマ DSL（`*.atoms`）

コードの言語から独立した型と語彙を、空でない説明文つきで宣言します。

- **基本型**: `Unit`, `Bool`, `Text`, `Z`, `Q`, `Fp(p)`
- **代数的データ型**: `data` による列挙型・タグ付き直和型（正の自己再帰のみ許可）
- **コレクション・組**: `Option<T>`, `List<T>`, `Set<T>`, `Map<K, V>`（有限型または参照キー）、タプル `(T1, T2)`
- **構造のつながり**: `Ref<E>`, `Owned<E, self>` / `Owned<E, parent>`、有向辺 `arrow`（`from` / `to` 端点）

```text
schema DeploySchema version 1 {
  data Env "デプロイ環境" {
    Dev "非本番の開発環境";
    Prod "本番環境";
  }

  data SameSite "セッション Cookie の SameSite 方針" {
    Strict "同一サイトのみへ厳格制限";
    Lax "トップレベル遷移のみ許可";
    None "クロスサイト送信を許可";
  }

  entity ProdService "3 層横断のデプロイ境界（K8s × TS × Terraform）" {
    env: Env "対象デプロイ環境";
    replicas: Z "Kubernetes Deployment のレプリカ数";
    pool_per_replica: Z "1 レプリカあたりの DB 接続プール数";
    db_max_conns: Z "Terraform RDS の max_connections 上限";
    tls_enforced: Bool "TLS 通信強制の有無";
    cookie_samesite: SameSite "セッション Cookie の SameSite 属性";
  }
}
```

## 4. 設計ルール DSL（`*.law`）— 全 7 プリミティブ

守るべきルール、公開境界、状態遷移、修正の許容範囲、モデル間の対応、段階移行はすべて **7 つの直交プリミティブ** で書きます。

| # | プリミティブ | 書けること・主な句 |
| ---: | --- | --- |
| 1 | `view` | 補助計算や派生値（`match`・`forall`・`exists`・算術・補助参照）。任意で `observe_cost` を指定可能 |
| 2 | `expose` | 公開境界（`reads`・`optional_reads ... cost`・`observe_cost`）。共有インターフェースと局所被覆を定義 |
| 3 | `invariant` | 守るべきルール（`required` / `optional`、任意の前提 `when`）。`required` は `verify` の必須ゲート・`solve` の保存対象、`optional` は `verify --include-optional` で非ブロッキング `warning` として報告 |
| 4 | `operation` | 状態遷移（`x.f' = expr;`、任意の前提 `when`）。無ガードや有限制御の遷移は `verify --all-words` で判定し、数値ガード付き遷移は `tla export` へ渡す |
| 5 | `change` | 修正してよい範囲（変えない `fix`、変えてよい `allow x.f = expr [cost C]`、`observe_cost`、変更後の `x.f'` を使う `goal`、環単元条件 `D(g)` の `invertible`） |
| 6 | `correspondence` | スキーマ間・サービス間・版間・粒度間の対応関係（`map`, `lift`, `domain`, `preserve`, `translate`, `check_word`, `lift_word`, `symmetry`, `transition`, `allow_symmetry`） |
| 7 | `migration` | 段階移行の条件（`max_concurrent_changes`, `max_temporary_bridges`, `max_steps`, `bridge`, `phase`, `step`） |

```text
law DeployRules using DeploySchema {
  expose pub_surface(s: ProdService) {
    reads s.env, s.replicas, s.tls_enforced, s.cookie_samesite;
  }

  invariant required pool_exhaustion_safe(s: ProdService) when s.env == Env.Prod {
    s.replicas >= 4 and s.replicas <= 10 and
    s.pool_per_replica >= 10 and s.pool_per_replica <= 20 and
    s.replicas * s.pool_per_replica <= s.db_max_conns
  }

  invariant required session_transport_hardened(s: ProdService) when s.env == Env.Prod {
    s.tls_enforced and s.cookie_samesite != SameSite.None
  }

  change harden_and_fit(s: ProdService, p: Z, ss: SameSite) {
    fix s.env;
    fix s.replicas;
    fix s.db_max_conns;
    fix s.tls_enforced;
    allow s.pool_per_replica = p cost 1;
    allow s.cookie_samesite = ss cost 1;
  }
}
```

> **`when` ガードの扱い**: `when` の前提が偽なら、その対象は `not_applicable`（対象外）となり、成立にも違反にも数えません。前提の判定に `missing`（未観測）が絡むときは、本体の値にかかわらず `established` にせず、ガード側の欠測スロット付きで `undetermined` を返します。

## 5. 観測データ DSL（`*.archmap`）

`.archmap` には結論やソルバ指示を入れず、外部から観測した次の 4 つだけを記録します。

1. **`origin`**: `Origin.mode`（`observed` | `proposed` | `specification`）と `Origin.kind`（`static_analysis` | `runtime_observation` | `llm_candidate` | `human_adopted`）、任意の既定アンカー `@ "rel/path:L1-L2"` と `note` を宣言します。
2. **`snapshot`（および `extends`）**: `subject`, `update`, `remove`、全称ルール `forall x: E` の確定に必要な網羅記録 `complete E [where field == subj]`、未確認の `candidate` 値（有限列挙・有限 `Text` 候補含む）や `candidate alias u1 == b1` を書きます。
3. **`interpretation`**: 1 つのスナップショットに対する複数の解釈分岐（`branch`、任意パラメータと `where` 制約）を記録します。
4. **`trace`**: ブラックボックス処理の入出力ログ（`[step1, step2] => value;`）を記録し、`plan-obs --from-trace` の最小線形モデル復元に使います。

```text
archmap DeployObs using DeploySchema {
  origin sa_k8s observed via static_analysis @ "deploy/api.yaml:1-6";
  origin sa_app observed via static_analysis @ "src/db-pool.ts:1-5";
  origin sa_iac observed via static_analysis @ "infra/rds.tf:1-6";

  snapshot v2 by sa_k8s {
    subject api: ProdService @ "deploy/api.yaml:1-6" {
      env              = Env.Prod;
      replicas         = 8 @ "deploy/api.yaml:6-6";
      pool_per_replica = 15 by sa_app @ "src/db-pool.ts:2-2";
      db_max_conns     = 120 by sa_iac @ "infra/rds.tf:4-4";
      tls_enforced     = true by sa_app @ "src/db-pool.ts:3-3";
      cookie_samesite  = SameSite.Strict by sa_app @ "src/db-pool.ts:4-4";
    }
    complete ProdService by sa_k8s @ "deploy/api.yaml:1-6";
  }
}
```

## 6. 統一レスポンス形式（`archsig.response/1`）

すべてのコマンドは結果の種類（成立・反証・判定不能・中断・エラー）を問わず、標準出力に 1 行の決定論的な JSON（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を出力します。読みやすく表示したいときは `--format pretty` または `-H` / `--human` を付けてください。

```json
{
  "format": "archsig.response/1",
  "semantics": "archsig/0.6.0",
  "command": "solve",
  "verdict": "refuted",
  "exit_code": 1,
  "interrupt_kind": null,
  "handle": "h_sol_9f2a4c",
  "summary": "許容変更 rebalance_shards では整数解が存在しません（有理数上では可解、mod 4 で障害）",
  "findings": [
    {
      "id": "f_01",
      "kind": "obstruction",
      "severity": "blocking",
      "code": "integer_prime_power_unsolvable",
      "title": "整数修復障害（2^2 = 4 で局所非可解）",
      "detail": { "task_name": "rebalance_shards", "all_reeval_verified": true, "modulo": "4", "rational_solution": "-1/2", "snf_agrees": true },
      "locations": [
        {
          "path": "services/cluster/shards.rs",
          "line_start": 42,
          "line_end": 58,
          "origin_id": "sa_cluster",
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
      "options": ["relax_integer_constraint", "expand_allow_scope"],
      "reason": "整数制約を見直すか、許容変更にシャード増設フィールドを追加する判断が必要です"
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

主なフィールドの見方:
- **`verdict`**（8 種）: `established`, `refuted`, `undetermined`, `usage`, `invalid`, `unsupported`, `error`, `interrupted`。
- **`handle` と `evidence_ref`**: 計算コマンドは決定論的なハンドル（`h_<cmd3>_<hex>`）を発行し、`.archsig/store/<handle>.json` と `.archsig/evidence/<handle>.json` に保存します（保守・情報コマンドや計算前エラーでは `null`、`show` と `explain` は参照元のメタデータを引き継ぎます）。
- **`findings[]`**: 11 種の `kind`（`violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`）、`code` ごとに厳格検証される `Object` 型の `detail`、由来つきの 1-based `locations[]` を持ちます。
- **`candidates[]`**: `<handle>#<index>` で後続コマンドに渡せる番号つきの修正・合流候補です。
- **`missing_slots[]` と `next_actions[]`**: 未観測スロットの一覧と、次に取るべき行動（`run_command` / `record_observation` / `run_tla` / `adjust_limit` / `ask_human`）を示します。
- **`proof_scope`**: 検証範囲を示すメタデータです。`scope_kind`（`exact_algebraic_model` | `bounded_model_check` | `partial_evaluation`）、`backends_used`、`source_freshness`（`fresh` | `stale` | `unchecked`）、`applicability_satisfied`、`bounded`、`vacuously_true_empty_fiber`、`reevaluation_verified`、`caveat` を含みます。

## 7. 終了コード一覧（全 10 種）

| 終了コード | `verdict` | 意味 |
| ---: | --- | --- |
| `0` | `established` | ルール成立、修正案を発見、または保守・情報コマンドが成功 |
| `1` | `refuted` | ルール違反、競合、解なし、鮮度不一致、または `fmt --check` の書式差分 |
| `2` | `undetermined` | 未観測依存、空ファイバー、適用条件外、または計算上限の超過 |
| `64` | `usage` | 引数・フラグの指定ミス（`conflicting_flags`）や既定スナップショットの曖昧さ |
| `65` | `invalid` | DSL の構文・型・参照・結論注入エラー、古いハンドル、`--locked` での鮮度不一致 |
| `69` | `unsupported` | 非対応の外部機能（TLA+ 出力の非対応型など） |
| `70` | `error` | I/O エラー、排他ロック競合、または内部エラー |
| `124` | `interrupted` | `--timeout` 超過（`interrupt_kind: "timeout"`） |
| `130` | `interrupted` | `SIGINT` による中断（`interrupt_kind: "SIGINT"`） |
| `143` | `interrupted` | `SIGTERM` による中断（`interrupt_kind: "SIGTERM"`） |

## 8. 人間向け表示（`-H`）と監査証跡（`evidence.json`）

どのコマンドでも `-H` / `--human` を付けると、判定バナー・要約・行番号つき検出項目・次の一手・`proof_scope`・証跡パスをターミナル向けに整形表示します。`archsig explain <handle> -H` を実行すると、**Observed Facts & Sources**・**Applicability Checks**・**Backends & Evidence Summary**・**Re-evaluation & Verification** の 4 セクションでオフライン根拠を確認できます。

代数的証明データ・極小衝突集合（MUS）・元ルールでの独立再検算ログなどの詳細な証跡は `.archsig/evidence/<handle>.json` に保存されます。`archsig show <handle> --evidence` または `--full-evidence` でいつでも全文を確認できます。
