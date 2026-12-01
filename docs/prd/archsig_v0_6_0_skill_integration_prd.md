# ArchSig v0.6.0 同梱 SKILL 統合（Phase 1〜6 対応）およびマイルストーン実測 QA PRD

## 1. 問い

ArchSig v0.6.0（Phase 1〜6 で整備された Observed 19 種・SHIGURE 17 種の計 36 問い、統一 CLI 10 コマンド、および AAT 第VI部観測コア）を同梱 SKILL `archsig-observe` から一貫して駆動し、既存リポジトリの理解・変更検討・再観測を、どこまで数学的・認識論的規律を保ったまま実在する OSS へ適用できるか。また、代表 OSS での通し実測から見える使い勝手・表現力・性能/RSS の実際の不足は、後続フェーズ（Issue #6376 Phase 8〜10）のどこを優先すべきかを示すか。

---

## 2. 現状診断と一次参照先

### 2.1 完了済みの製品基盤（Issue #6376 Phase 1〜6）

Issue #6376 の Phase 1〜6（#6377・#6403・#6431・#6479・#6588・#6619）により、ArchSig v0.6.0 の計算核と CLI 運用基盤は次まで到達している。

- **36 種の問い**: Observed 19 種（`build` / `assemble` / `assemble_map` / `evaluate` / `check` / `map` / `compose` / `compare` / `localize` / `diagnose` / `solve` / `repair` / `quotient` / `needed` / `prepare` / `scopes` / `candidate` / `apply` / `observe`）と SHIGURE 17 種（`shigure_preservation` / `shigure_solve` / `shigure_interaction` / `shigure_diagram` / `shigure_path` / `shigure_transfer` / `shigure_robustness` / `shigure_chevalley` / `shigure_observations` / `shigure_lift` / `shigure_artin` / `shigure_diagnostics` / `shigure_atlas` / `shigure_occurrence` / `shigure_partial` / `shigure_revision` / `shigure_multisource`）。
- **10 種の CLI サブコマンドと Phase 6 運用基盤**: `check` / `run` / `reobserve` / `digest` / `inspect`（入力・結果両モード）/ `evidence`（単体照合および `--root --all` リポジトリ一括鮮度検証）/ `impact`（無効化錐 $\operatorname{Cone}(\Delta)$ 差分影響分析）/ `law-fibers` / `version` / `help`。`--project`（`archsig.project/1`）・`--ask-file`・`--format json|pretty|human`・`--detail concise|full`・`--jobs`・`--timeout`・`--shigure-limit`（33 項目一元管理）・`--max-file-bytes`・Observed+SHIGURE 混在実行・通常 `reading` 自動 lowering・`Snapshot.candidates` 多源トリアージ・21 種 `SilenceReason` の対処案内を備える。

### 2.2 現状のギャップ

現行の同梱 SKILL（`tools/archsig_v0.6.0/skills/archsig-observe/SKILL.md`）は Phase 1 以前の構造のまま残っており、以下の乖離がある。

1. **Phase 6 新 CLI 未反映**: 語彙 digest 取得に旧式の一時 `bootstrap.law` 手順を案内しており、`archsig digest`・`inspect`・`--project`・`evidence --root --all`・`impact`・`--format` / `--detail` / `--jobs` / `--timeout` / `--shigure-limit`・`Snapshot.candidates` が未記載。
2. **SHIGURE 17 問いと混在実行の未接続**: SHIGURE 宣言 20 種・17 問い・通常 `reading` 自動 lowering・`@snapshot/subject.field` / `bind`・`$id` / `needed($shigure_id)`・`reobserve` SHIGURE 連携のいずれも手順・資産ともに存在しない。
3. **AAT 第VI部および G-139〜G-142 規律の未組み込み**: 第17章（出現同定・最小機能閉包・使用文脈同値・非一意最粗商・補助属性の分離 vs 操作保存）、第18章（部分提示の補完空間へ要求 Law を入れない規則・強 Kleene vs 超評価・$E/U/G/Q$・開領域の参照ファイバー局所網羅）、第19章（単調追記 vs 改訂スパン・無効化錐・SNF 再利用条件・高次衝突・最小由来支持）が読解・再観測手順へ組み込まれていない。
4. **単一ファイル肥大化リスク**: 現行 `SKILL.md` は 597 行に文法・例・規律が混在しており、Phase 1〜6 の内容をそのまま追記するとエージェントの常時読込コンテキストが肥大化し、参照精度が下がる。
5. **実 OSS 通し実測の未実施**: Phase 1〜6 統合後のバイナリ＋同梱 SKILL で実在 OSS を通し実行した一次証拠がなく、Phase 8〜10 の優先順位付けや `tools/archsig_v0.6.0/README.md` のリリース差し止め解除判断の根拠が揃っていない。

### 2.3 一次参照先

| 領域 | 参照先 |
| --- | --- |
| 製品コンセプト・責務境界 | [ArchSig v0.6.0 製品コンセプト](../tool/archsig_v0_6_0_concept.md)、[Tooling ガイドライン](../tool/guideline.md)、[責務分担](../tool/archmap_lawpolicy_archsig_responsibility_charter.md) |
| 現行 I/O・CLI 仕様 | [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md)（`definitions.md`・`inputs.md`・`law.md`・`computations.md`・`execution.md`・`results.md`・`validation.md`）、[クレート README](../../tools/archsig_v0.6.0/README.md) |
| AAT 第VI部 数学本文 | [第17章](../aat/algebraic_geometric_theory/part_6/chapter_17_occurrence_identity_and_observation_vocabulary.md)、[第18章](../aat/algebraic_geometric_theory/part_6/chapter_18_partial_presentations_and_open_domains.md)、[第19章](../aat/algebraic_geometric_theory/part_6/chapter_19_observation_revision_and_source_integration.md) |
| SHIGURE 設計・特殊化 | [n1019](../note/n1019_shigure_representability_design.md)、[n1020](../note/n1020_shigure_polynomial_specializations.md)、[n1021](../note/n1021_unified_tool_suite_rising_sea.md)、`research/designs/G-139`〜`G-142` |
| 作業・QA・文書規律 | [Workflow ガイドライン](../workflow/guideline.md)、[語彙ルール](../workflow/vocabulary.md)、[PRD ガイドライン](guideline.md)、[ArchSig QA Loop](../../.codex/skills/archsig-qa-loop/SKILL.md) |
| 親計画・前提実績 | GitHub Issue #6376（全体トラッキング）、#6619（Phase 6 完了） |

---

## 3. Target Statement

1. 配布用同梱 SKILL `tools/archsig_v0.6.0/skills/archsig-observe/` を、ArchSig v0.6.0（Phase 1〜6）の全 10 CLI コマンド・全 36 問い（Observed 19 種＋SHIGURE 17 種）・AAT 第17〜19章および SHIGURE（G-139〜G-142）の認識論・数学規律を網羅した**段階的開示構造の自己完結バンドル SKILL** へ刷新し、同梱の全最小例が隔離環境で実 `archsig` バイナリにより無改変再現できることを検証する。
2. 同梱 SKILL 刷新後の確定コミット（Mac `--release` バイナリ＋更新済み同梱 SKILL）に対し、`$archsig-qa-loop` 規約に従ったマイルストーン実測 QA（現行仕様書ベースの CLI 検証＋代表 OSS 1〜2 題材での同梱 SKILL 通し実測・独立参照による精度測定・実行時間/最大 RSS 実測）を完遂し、finding と Phase 8〜10 の優先順位判断材料およびリリース差し止め解除可否の判断材料を tracking Issue へ集約する。

---

## 4. 設計方針とアーキテクチャ

### 4.1 単一入口＋段階的開示（Progressive Disclosure）構成

利用者の入口は [製品コンセプト §5](../tool/archsig_v0_6_0_concept.md#5-利用体験ai-agent-skillを入口にする) に従い「既存リポジトリと、理解したいこと・実現したい変更」である。SKILL を複数へ乱立させるとトリガー衝突や認識論規律の重複・乖離を招くため、OpenAI Codex・Anthropic Claude・`agentskills.io` の公式 SKILL 作成標準に沿って **単一の同梱 SKILL `archsig-observe` を入口とし、3 段階の段階的開示（Level 1: フロントマター発見 → Level 2: `SKILL.md` 本文 → Level 3: `references/`・`scripts/`・`assets/` オンデマンド読込・実行）** を採用する。

```text
tools/archsig_v0.6.0/skills/archsig-observe/
├── SKILL.md                           # 入口（常時読込・目安 400 行以内、500 行上限厳守）
├── agents/
│   └── openai.yaml                    # Codex / OpenAI 向け UI 表示名・自動起動ポリシー設定
├── scripts/
│   └── verify-assets.sh               # 隔離出力先で全同梱資産を実 archsig バイナリ検証する POSIX sh スクリプト
├── references/                        # すべて SKILL.md から直接 1 階層参照（100 行超は冒頭 TOC 必須）
│   ├── cli-workflow.md                # Phase 6 統一 CLI 10 コマンド・project/1・出力制御・終了コード・21 種 SilenceReason
│   ├── inputs-and-dsl.md              # 3つの基本入力スキーマ・Origin.kind・Snapshot.candidates・Law DSL・SHIGURE 20 宣言・自動 lowering
│   ├── shigure-routing.md             # 4つ組定式化・G-139〜G-142 / AAT 第17–19章→全 36 問い目的別ルーティング・係数域/点域・落とし穴
│   ├── observation-discipline.md      # 使用文脈読解・根拠照合・AAT 第17–19章の実践手順・law-fibers 十分性と診断保存・精度評価
│   └── common-loop.md                 # Observed 変更計画・assemble ループ（Phase 6 CLI 追従版）
└── assets/                            # 静的サンプル・archsig.project/1 テンプレート群（実行スクリプトを混在させない）
    ├── (既存 9 系統資産)               # 非退行・Phase 6 CLI で検証維持
    ├── phase6-workflow/               # archsig.project/1・digest・inspect・混在 run・needed・evidence --all・impact・reobserve
    ├── shigure-design-paths/          # Phase 1–2: preservation / solve / interaction / diagram / path / transfer
    ├── shigure-families-diag/         # Phase 3–4: robustness / chevalley / observations / lift / artin / diagnostics / atlas
    └── shigure-observation-core/      # Phase 5–6: occurrence / partial / revision / multisource (Snapshot.candidates + --root)
```

公式 SKILL 作成ガイドの以下 5 原則を設計規約として適用する。

1. **フロントマターと配布メタデータ**: `SKILL.md` の YAML フロントマターは `agentskills.io` 準拠とする（`name: archsig-observe` は 64 文字以内で親ディレクトリ名と完全一致、`description` は 1,024 文字以内の三人称表現で「何をするか（What）」と「いつ使うか（When）」を明示し、カタログ省略に備えて中核トリガーを冒頭へ置き、テスト修正や実行時性能計測などの対象外タスクでの誤発動を抑止する。任意欄 `compatibility`（500 文字以内）に `archsig 0.6.0` 単一バイナリ前提・Python 非依存を記す）。Codex 互換のため `agents/openai.yaml`（`interface.display_name`・`short_description`・`policy.allow_implicit_invocation`）を同梱する。
2. **1 階層フラット参照と冒頭目次（TOC）**: `references/` 5 文書はすべて `SKILL.md` から直接 1 ホップでリンクし、「どの場面でどの文書を読むか」の起動条件を併記する。`references/*.md` 間の多段リンクに依存する構成を避け、100 行を超える参照文書には冒頭に簡潔な目次を置く。
3. **自由度の使い分け（高自由度 vs 低自由度）**: コードの使用文脈読解・対象業務範囲の切り出し・人間向け説明のような文脈依存の判断は**高自由度（方針と反例による誘導）**で書く。一方、CLI 呼出し順序（`digest` → `check` → `run` → `evidence --root --all` → `impact` → `reobserve` の検証・修正・再検証ループ）、`Origin.kind` / `Snapshot.candidates` 書式、終了コード・`SilenceReason` 処理など壊れやすい定型操作は**低自由度（厳密手順および `scripts/` 実行）**へ寄せる。
4. **簡潔性・読者の一貫性・メタ記述の排除**: 文書の読者を**実行する AI エージェント**に固定し、シンプルで読みやすい直接的な指示文で書く。エージェントが既に持つ一般知識（JSON 基本構文・Git 基本操作・一般プログラミングや教科書的説明）は省き、ArchSig 固有の 36 問い・21 種 `SilenceReason`・AAT 第17〜19章の非自明な落とし穴だけにコンテキストを割く。「ここでは〜を扱います・〜は書きません」「段階的開示のため別ファイルに置きます」のような自己説明・メタ記述・読者不明の前置き・PRD 方針の転記を入れない。同じ禁止事項や過度な注意書きを複数ファイル・複数節で反復せず、必要な規則だけを 1 箇所に簡潔に書く。
5. **自己完結性**: 研究リポジトリ本体（`docs/` や `tools/archsig_v0.6.0/tests/fixtures/` 等）への外部参照を同梱 SKILL 内に残さず、配布バンドル（`bin/archsig` + `skills/archsig-observe/`）のみで完結させる。Python 等の外部ランタイムも要求しない。

### 4.2 責務分離と非妥協の認識論・数学規律

同梱 SKILL は、以下の責務境界と数学的規律を操作手順として強制する。

| 層 | SKILL が置くもの | 絶対に置かないもの |
| --- | --- | --- |
| **Atom 定義** (`archsig.atom-definition/1`) | コード実体から独立した共通語彙・型・`meaning`・依存 digest | 観測値、診断結果、場当たり的な語彙の無断増殖 |
| **Law** (`archsig.law/2`) | 保存 Law（`required`/`optional`）・`view`・`local`・許容変換 `change`（$H$）・目的評価条件（$P$）・SHIGURE 宣言 | 特定 snapshot/subject の観測値直書き、計算結論の注入 |
| **ArchMap** (`archsig.archmap/2`) | ソース位置（UTF-8 byte span）と由来（`mode` + `kind`）付きの原始事実、`Snapshot.candidates` 競合候補 | `mismatch`/`violation`/`obstruction` 等の結論、cover・行列・証明書、テストコードや実行時レース計測 |
| **問い** (`--ask` / `--ask-file` / `archsig.project/1`) | 宣言・対象・係数域/点域・有限上限の選択 | 暗黙ファイル探索、適用条件や予算の黙殺 |
| **計算核** (`archsig` バイナリ) | 3つの基本入力＋問いからの決定的代数/幾何計算、`mathematical_model_reevaluation`、型付き反例・`undetermined` 出力 | コード忠実性の保証、欠測の `0`/`false`/`[]` 補完 |
| **復元・再観測**（SKILL＋人間） | 計算解の実コードへの復元（遷移原子性・位相前提の確認含む）、変更後コードの新 revision 再観測と再検証 | `mathematical_model_reevaluation` をコード適合証明へすり替えること、旧 revision の結論流用 |

加えて、AAT 第VI部および SHIGURE（G-139〜G-142）の以下の定理・反例を、LLM の具体的な誤り防止手順へ翻訳して組み込む。

1. **由来とモードの厳格分離**: `Origin.kind`（`static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted`）を SHIGURE 参照先では必須とし、`Origin.mode`（`observed` / `proposed` / `specification`）と混同しない。`llm_candidate` を検証前に採用事実へ昇格させない。
2. **出現同定と語彙設計（AAT 第17章）**: 名前一致だけで出現を統合せず使用文脈同値を確認する。部分記録下では一意な最粗健全商が存在しない場合があること（例 17.7）、評価分離に必要な補助属性値域と操作保存の健全同定に必要な値域は異なり得ること（定理 17.10–17.11・例 17.12）、別名（同定）と変換（操作）を区別すること（例 17.13）を手順化する。
3. **部分提示・欠測・開領域（AAT 第18章）**: 未観測スロットは明示不在・`0`/`false`/`[]`/`none` と厳格分離し、**検査対象の要求 Law を補完空間 $\operatorname{Comp}(P)$ へ決して注入しない**（例 18.2）。不整合時は MUS（定理 18.3）を辿る。強 Kleene の `?` は相関式で保守的になるため超評価・アフィン正規化と区別する（例 18.7）。解の 4 量化（$E/U/G/Q$、命題 18.11）と最小 hitting set（定理 18.12）を使い分ける。部分観測された開領域では、参照ファイバーの局所網羅 $p_A^{-1}(B) \subseteq X_s(A_0)$ を確認せずに全称成立や存在反証を大域主張しない（例 18.15・定理 18.16）。
4. **改訂・無効化錐・多源統合（AAT 第19章）**: 単調追記と改訂スパン $P_1 \hookleftarrow P_0 \hookrightarrow P_2$ を区別し、旧値と新値の合併を禁止する。変更影響は構文依存ではなく `archsig impact` / `shigure_revision` の意味的無効化錐 $\operatorname{Cone}(\Delta)$（定理 19.4・例 19.5）で判定する。SNF 再利用は作用素確定かつ不変のときに限る（定理 19.7）。多源候補は上書きせず `Snapshot.candidates` へ保持し、対ごとの整合から全体整合を結論しない（高次衝突・定理 19.9）。検証優先順位は `shigure_multisource` の最小由来支持・トリアージ（定理 19.11・例 19.13）に従い、検証で仮説が反証された場合は改訂スパンで事実を記録し直して再計算する。
5. **複数実現・係数域/点域・診断解釈の規律（G-139〜G-142）**: 観測整合な実現族を 1 点へ恣意的に潰さず、空実現ファイバーを空虚な成立と扱わない。`algebraic_closure`・`Q_points`・`Z_points`・`Fp_points`・`universal_ring` の差を明示する。診断 Betti 次元 $\beta_1$ の増減だけで意味障害を断定せず、指定障害類 $\kappa_b$ および Atlas 条件 C0–C6 と分けて解釈する。

### 4.3 4つ組タスク定式化と全 36 問いの目的別ルーティング

ユーザーから受ける実務依頼を「**(1) 現状実現・(2) 保存 Law・(3) 許容変換 $H$・(4) 目的評価条件 $P$**」の 4 つ組で整理し、目的に応じて Observed 19 種・SHIGURE 17 種・Phase 6 運用コマンドへ過不足なく誘導する。

- **初期観測・鮮度確認・差分影響**: `digest` → `check` → `inspect` → `evidence --root --all` → `impact`
- **基本評価・整合・比較・組立て**: `evaluate` / `check` / `build` / `map` / `compose` / `compare` / `assemble` / `assemble_map`
- **変更探索・修復・必要情報ループ**: `prepare` / `observe` / `scopes` / `solve` / `repair` / `candidate` / `apply` / `quotient` / `needed`、および通常 `reading` 自動 lowering による `shigure_preservation` / `shigure_solve` / `shigure_interaction`
- **複数 PR 統合・段階移行・状態移送（G-140）**: `shigure_diagram` / `shigure_path` / `shigure_transfer`
- **複数解釈下の頑健性・追加観測最小化（G-140–G-142）**: `shigure_robustness` / `shigure_chevalley` / `shigure_observations`
- **高次変形・局所大域障害・解像度比較（G-141–G-142）**: `localize` / `diagnose` / `shigure_lift` / `shigure_artin` / `shigure_diagnostics` / `shigure_atlas` / `law-fibers`
- **出現同定・部分提示・改訂再利用・多源トリアージ（AAT 第17–19章）**: `shigure_occurrence` / `shigure_partial` / `shigure_revision` / `shigure_multisource`（`run --root`）・`reobserve`

### 4.4 既知の適用境界（Phase 1〜6 時点）と人間判断 4 点

現行実装で `undetermined`（`partial`, exit `2`）または対象外となる代表境界を SKILL 内で明示し、無理な近似や Law の弱化を禁止する。

- **未対応の代表境界**: 整数線形不等式（`Z` の `<`/`<=`/`>`/`>=` の修復・SHIGURE lowering）、`change` による `Ref` / `owner` / `Map` / subject roster の再配線（有限候補の `design.*`＋`assemble` を除く）、`Q_points`/`Z_points` の非線形点存在、SHIGURE Reading Bridge のガード付き `change`・`if`/`match`・量化・非スカラー域、`impact` の非線形/複雑式/未対応 SHIGURE 宣言に対する fail-closed 分類、33 種 `ShigureLimits` 超過。
- **人間判断へ戻す 4 点**: (1) 実装慣習を保存 Law へ採用するか、(2) 複数解釈が残る枢要なコード読解の確認、(3) 解空間が空（`refuted`）のときにどの制約や変更範囲を見直すか、(4) 複数解・残余自由度からどの案を採用するか。

---

## 5. 要求仕様

- **R1（段階的開示構造・公式標準準拠・文体品質・バンドル自己完結性）**: `tools/archsig_v0.6.0/skills/archsig-observe/` を `SKILL.md`（目安 400 行以内・500 行上限厳守、`agentskills.io` 準拠フロントマター）＋ `agents/openai.yaml` ＋ `scripts/` ＋ `references/` 5 文書（`SKILL.md` から 1 階層直接参照・100 行超は冒頭 TOC 必須）＋ `assets/` に再構成する。高自由度（読解方針）と低自由度（CLI 検証ループ・書式規約）を書き分け、実行エージェント向けのシンプルで読みやすい直接的な指示文に徹すること（読者不明の文、「ここは〜します／〜は書きません」等のメタ記述・自己暗示的な前置き、一般知識の冗長説明、過度な注意書きの反復を含めない）。研究リポジトリ外部ファイルや Python への依存を持たず、配布バンドル（`bin/archsig` + `skills/archsig-observe/`）および開発ビルド（`target/release/archsig`）のいずれでも動作すること。
- **R2（Phase 6 統一 CLI ワークフロー全面反映）**: 10 サブコマンドすべて、主要フラグ（`--project`・`--ask-file`・`--format`・`--detail`・`--jobs`・`--timeout`・`--shigure-limit`・`--max-file-bytes`・`--root`・`--all`・`--create-parents`・`--overwrite`・`--no-fsync`・`--verbose`・`--progress`）、`archsig.project/1` スキーマ、終了コード体系（`0/1/2/64/65/69/70/74/124/130/141/143`）、および 21 種 `SilenceReason` の読み分け・対処手順を現行仕様書と一致させて反映すること。旧 `bootstrap.law` 手順は `archsig digest` へ置き換えること。
- **R3（全 36 問いの目的別ルーティングと混在実行手順）**: Observed 19 種・SHIGURE 17 種の計 36 問い、通常 `reading` 自動 lowering、Observed＋SHIGURE 混在 `run`、`$id` / `needed($shigure_id)` / `@snapshot/subject.field` / `bind`、`reobserve` SHIGURE 連携、`Snapshot.candidates` 多源トリアージ（`run --root`）を、用途別の選択基準と具体例つきで案内すること。
- **R4（AAT 第VI部・SHIGURE の認識論・数学規律）**: 4.2 節の層分離・結論注入禁止・由来 4 種とモード 3 種の分離・AAT 第17〜19章の具体手順（例 17.7/17.12/17.13、例 18.2/18.7/18.15、例 19.5/19.9/19.13 相当の注意点）・G-139〜G-142 の解釈規律・4.4 節の適用境界と人間判断 4 点を明文化すること。
- **R5（同梱 `assets/`・`scripts/` の整備と実バイナリ全件検証）**: 既存 9 系統資産の動作を維持しつつ、新規 4 系統（`phase6-workflow`・`shigure-design-paths`・`shigure-families-diag`・`shigure-observation-core`）を `assets/` へ追加し、架空の最小仕様例であることを明記したうえで、実 `archsig` バイナリで全資産のコマンド・期待状態（`established` / `refuted` / `undetermined`）および終了コードを再現検証するスクリプト `scripts/verify-assets.sh` を備えること。
- **R6（恒久文書との最小同期とテスト独立性）**: `tools/archsig_v0.6.0/README.md` および `docs/tool/archsig_v0_6_0_io/` において同梱 SKILL の構成・手順説明に乖離があれば同期する。Rust の製品テスト（`cargo test`）から SKILL 本文を検査する依存は作らない。
- **R7（マイルストーン通し実測 QA: `$archsig-qa-loop`）**: R1〜R6 マージ後の確定コミット（Mac `--release` バイナリ＋更新済み同梱 SKILL）を対象に、`.codex/skills/archsig-qa-loop/SKILL.md` の手順と記録形式に従って次を実施し、tracking Issue へ証拠を集約すること。
  1. 現行仕様書（`docs/tool/archsig_v0_6_0_io/`・`tools/archsig_v0.6.0/README.md`）から抽出した CLI 実測項目（Phase 6 新コマンド・混在実行・異常入力・`--jobs`/`--timeout`/代表規模の実行時間と最大 RSS を含む）。
  2. SKILL 執筆セッションから独立した新規セッション（クリーン実行者）による、実在 OSS 1〜2 題材（固定 revision、テストコード除外、仕様・規約・ふるまいの 3 由来を含む）への更新済み `archsig-observe` 通し実測。独立参照読解に基づく precision・recall・不明内訳（分母明記）、試行終了状況（完遂/中断/不能/未実施）と観測結果の二軸集計、CLI 接続実測・`evidence --root --all`・`impact`・SHIGURE 問い適用結果・実行時間/最大 RSS、`references/` 参照漏れや手順詰まりの観測、および `description` に対するトリガー判定確認（起動すべき依頼・起動すべきでない依頼の双方）を記録する。
  3. finding（既知制限・既知問題・新問題・仕様曖昧さ）を分類し、Phase 8〜10（旧 Phase 7〜9）の優先順位提案および `tools/archsig_v0.6.0/README.md` リリース差し止め解除可否の判断材料を人間へ引き渡す。

---

## 6. 受け入れ条件（Acceptance Criteria）

| ID | 区分 | 達成条件と一次証拠 |
| --- | --- | --- |
| **AC1** | SKILL 構造・標準準拠・文体・自己完結性 | `tools/archsig_v0.6.0/skills/archsig-observe/` が `SKILL.md`（目安 400 行以内・500 行未満、`agentskills.io` 準拠フロントマター `name`/`description`/`compatibility`）＋ `agents/openai.yaml` ＋ `scripts/` ＋ `references/` 5 文書（`SKILL.md` からの 1 階層直接参照・100 行超は冒頭 TOC 付き）＋ `assets/` に整理され、実行エージェント向けのシンプルで読みやすい直接的な指示文になっていること（読者不明の文・メタ記述・過度な注意書きの反復がないこと）。研究リポジトリ外部パスや Python への依存がゼロであり、一時ディレクトリへコピーしたバンドル単体（`bin/archsig` + `skills/archsig-observe/`）から全手順・リンクが自己完結に解決できる実測証拠があること。 |
| **AC2** | Phase 6 CLI 網羅・仕様一致 | 10 サブコマンドすべて、主要フラグ、`archsig.project/1`、終了コード体系、および 21 種 `SilenceReason` の説明が現行仕様書（`docs/tool/archsig_v0_6_0_io/`）および実バイナリの `--help` / 実行出力と一致し、旧 `bootstrap.law` 手順が `archsig digest` へ完全に置き換わっていること。 |
| **AC3** | 全 36 問いルーティング・混在実行 | Observed 19 種・SHIGURE 17 種の全 36 問い、通常 `reading` 自動 lowering、Observed＋SHIGURE 混在実行、`$id` / `needed($shigure_id)` / `@snapshot/subject.field` / `bind`、`reobserve` SHIGURE 連携、`Snapshot.candidates` 多源トリアージが、4つ組定式化に基づく目的別ルーティング表と具体手順へ接続されていること。 |
| **AC4** | 認識論・AAT 第VI部・SHIGURE 規律 | 結論注入禁止、由来 4 種とモード 3 種の厳格分離、AAT 第17〜19章の具体規律（出現同定・部分提示・改訂スパン・無効化錐・SNF 再利用・高次衝突・最小由来支持）、G-139〜G-142 の解釈規律（複数実現・係数域/点域・診断次元 vs 指定障害類）、`mathematical_model_reevaluation` と実コード復元/再観測の区別、Phase 1〜6 時点の適用境界と人間判断 4 点が欠落なく手順化されていること。 |
| **AC5** | 同梱資産の実バイナリ全件再現 | 既存 9 系統資産および新規 4 系統資産（`phase6-workflow`・`shigure-design-paths`・`shigure-families-diag`・`shigure-observation-core`）が、隔離出力先に対する `scripts/verify-assets.sh`（Mac `--release` バイナリ使用）で全件期待通り（`established` / `refuted` / `undetermined`・終了コード・期待出力構造）に通過し、実行ログが PR 証拠として残っていること。 |
| **AC6** | 恒久文書同期と品質ゲート | `tools/archsig_v0.6.0/README.md` 等の関連恒久文書と実装・同梱 SKILL に矛盾がなく、`cargo test --workspace` 非退行（SKILL 本文への製品テスト依存ゼロ）、`git diff --check`、不可視 Unicode 検査、語彙検査、PRD 外部参照ゼロ検査を通過していること。 |
| **AC7** | マイルストーン実測 QA 完遂・判断材料提出 | AC1〜AC6 完了後の確定コミット（SHA 固定・Mac `--release` バイナリ SHA-256 固定）に対し、`$archsig-qa-loop` 規約に従って現行仕様書ベース CLI 項目＋SKILL 執筆から独立した新規セッションによる代表 OSS 1〜2 題材での同梱 SKILL 通し実測を完遂し、(1) 試行終了状況と観測結果の二軸集計、(2) 独立参照に基づく precision/recall・不明内訳と分母、(3) 実行時間/最大 RSS、(4) トリガー適合確認（起動すべき／起動すべきでない依頼の双方）および参照読込漏れの有無、(5) finding 分類と再現手順、(6) Phase 8〜10 優先順位とリリース差し止め解除可否の判断材料を tracking Issue へ記録し、同梱 SKILL 項目を `実測完了・人間判定待ち` として人間へ引き渡していること。 |

---

## 7. 失敗判定条件（Failure Contract）

次のいずれか 1 件でも該当する場合、本 PRD は未達とする。

1. **旧仕様残存・仕様不一致**: 旧 `bootstrap.law` による digest 手順が残存する、または 10 サブコマンド・36 問い・21 種 `SilenceReason`・終了コード・`archsig.project/1` のいずれかに欠落または現行 I/O 仕様・実バイナリ挙動との食い違いがある。
2. **認識論・数学規律の逸脱**: 結論注入、由来 4 種またはモード 3 種の混同、未観測の `0`/`false`/`[]`/`none` 補完、要求 Law の補完空間への注入、複数実現や複数極小集合の恣意的 1 点化、`mathematical_model_reevaluation` のコード適合へのすり替えを許容または例示する記述がある。
3. **未検証・模擬出力・外部依存**: 実 `archsig` バイナリで未検証のコマンド例や模擬出力を証拠扱いする、または同梱 SKILL 内に研究リポジトリ外部ファイルへの相対リンク・Python 依存が残存する。
4. **コンテキスト肥大化・標準逸脱・文体劣化**: `SKILL.md` 本文が 500 行以上になる、フロントマター規約（`name` 一致・What+When `description`）・1 階層フラット参照・長文参照冒頭 TOC・`scripts/` と `assets/` の分離を破る、または「ここは〜します／〜は書きません」等のメタ記述・読者不明の文・過度な注意書きの反復が本文に混入している。
5. **QA 記録の不正・自動合格化**: AC7 において失敗・中断試行を分母から除外する、都合のよい試行だけを選ぶ、同梱 SKILL 実測を人間判定なしで自動合格にする、または既知問題・新問題の不一致を合格へ書き換える。
6. **スコープ外改変**: Rust CLI・計算核の新機能追加や仕様変更、保護対象数学本文の編集、CI への恒久 job 追加、`tools/archsig_v0.6.0/README.md` のリリース差し止め注記の無断解除を行う。

---

## 8. 実装計画（依存順の進行ステップ）

実装単位・PR 分割は `$prd-loop` が到達点とレビュー可能性から判断する。依存順は次の通りとする。

1. **段階的開示の骨格と参照文書群の設計・整備**:
   - `SKILL.md`（フロントマター規約・高/低自由度設計準拠）と `agents/openai.yaml` を整備し、`references/cli-workflow.md`・`inputs-and-dsl.md`・`shigure-routing.md`・`observation-discipline.md`・`common-loop.md`（1 階層直接参照・100 行超は冒頭 TOC 付き）を現行 I/O 仕様および AAT 第17〜19章・G-139〜G-142 と突き合わせて作成・更新する。
2. **同梱 `assets/`・`scripts/` 拡充と実バイナリ一括検証**:
   - 既存 9 系統資産の動作を保ちつつ、新規 4 系統（`phase6-workflow`・`shigure-design-paths`・`shigure-families-diag`・`shigure-observation-core`）と `scripts/verify-assets.sh` を整備し、隔離バンドル配置で Mac `--release` バイナリによる全件再現を確認する。
3. **恒久文書同期とバンドル自己完結性確認**:
   - `tools/archsig_v0.6.0/README.md` 等の参照整合を同期し、バンドル単体コピーでのリンク・コマンド自己完結性と品質ゲートを検証する。
4. **マイルストーン実測 QA（`$archsig-qa-loop`）の実施と SKILL 側修正の再検証**:
   - ステップ 1〜3 マージ後の確定コミットで、現行仕様書ベース CLI 項目と代表 OSS 1〜2 題材（固定 revision）の通し実測を実施し、証拠・精度・性能/RSS・finding を tracking Issue へ集約する。
   - QA で同梱 SKILL 側の明確な不備が見つかった場合は、QA 履歴を保持したまま SKILL 側を修正・マージし、新確定コミットで該当項目を再検証する（Rust 本体バグは新問題 finding として別 Issue 起票し本 PRD 外へ切り離す）。
5. **独立最終完了レビューと PRD 整理**:
   - AC1〜AC7 の一次証拠が揃った段階で、ツール専用 PRD 規律に従い独立 2-lane `$prd-completion-review` を実施し、`達成済み` 判定後に `docs/prd/guideline.md` の 5 条件に従って本 PRD を削除する。

---

## 9. 対象外（Non-goals）と停止条件

### 対象外

- ArchSig Rust CLI・計算核の新機能実装や仕様変更（Issue #6376 Phase 8〜9 相当の整数線形不等式修復、`Ref`/`Map` 再配線、AAT 付録 E、第21章後半、第20・12・23・24章、および Phase 10 相当のキャッシュ/予算最適化・外部手法接続）。
- 保護対象文書（`docs/aat/algebraic_geometric_theory/`・`docs/sft/`・`outreach/paper/`）の編集。
- `tools/archview/`・`tools/fieldsig/`・`website/` の改修。
- 配布バイナリのビルド自動化・GitHub Release 公開・CI への恒久 job 追加。
- `tools/archsig_v0.6.0/README.md` のリリース差し止め注記の解除（AC7 の判断材料を受けた人間の明示判断で別途行う）。

### 停止条件

次のいずれかに該当した場合は作業を止め、再現情報・論点・判断選択肢を人間へ報告する。

1. **製品本体の重大欠陥**: 実測 QA で ArchSig Rust 本体のクラッシュ・誤判定・仕様矛盾が発覚し、同梱 SKILL 側では回避できない場合（再現手順付き finding Issue を起票して引き渡す）。
2. **仕様の曖昧さ・矛盾**: 現行 I/O 仕様書の記述だけでは期待結果や SKILL 手順の正誤が一意に定まらない場合。
3. **人間判断関門**: 代表 OSS の採用水準、観測精度の合否判定、未解決 finding のリスク受入、Phase 8〜10 の優先順位決定、またはリリース差し止め解除の判断が必要な場合。
4. **ループ停止規約**: `$prd-loop` の stall 条件・構造チェックポイント・PRD 欠陥条件に該当した場合。
