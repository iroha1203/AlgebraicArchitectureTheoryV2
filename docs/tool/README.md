# Tool Docs

`docs/tool/` は ArchSig v0.6.x（現行 v0.6.1、プロトコル仕様 `archsig/0.6.0`）の製品コンセプト、仕様（contract）、編集ガイドラインを扱い、ツールが何を入力して何を計算・生成するかを定める（AAT の数学的主張は [理論本文](../aat/algebraic_geometric_theory/README.md) にある）。

## ArchSig v0.6.x（現行 v0.6.1）の入口

- [Tooling 編集ガイドライン](guideline.md): ツールの責務範囲、設計・Rust 品質・ファイル規模とモジュール境界、テストと代表規模ベンチマークの規律。
- [ArchSig 公開用語集](archsig_terminology.md): 外向け文書・同梱 SKILL・CLI のテキスト出力・QA やレビューの報告で使う標準語彙、最小核概念 6 語、独自造語・研究内部記号の言い換え・隔離ルール。
- [ArchSig v0.6.0 製品コンセプト（v0.6.x 共通）](archsig_v0_6_0_concept.md): 単体完結の検証・設計計算と、前段（言語非依存 SKILL による静的解析連携）・後段（TLA+ 連携）を結ぶハブ構想を含む製品像と設計原則。
- [ArchSig ⇔ TLA+（TLC）双方向連携仕様](archsig_tla_bridge.md): 状態・操作・保存ルールの TLA+ 導出（`tla export`）と TLC 結果・反例トレースの ArchMap 還流（`tla ingest`）の言語非依存規約。
- [ArchSig v0.6.x I/O 仕様（プロトコル仕様 `archsig/0.6.0`）](archsig_v0_6_0_io/README.md): Atom 定義・Law・ArchMap・問い・計算範囲・実行・型付き結果の実装要件。
- [Atom と Law のエンジン設計](archsig_atom_law_engine/README.md): 計算核の設計判断と具体例。
- [ArchSig v0.6.1 実装 README](../../tools/archsig/README.md): クレート構成、ビルド、CLI 実行、観測補助、テスト手順。
- [同梱 SKILL 群（全 7 本）](../../tools/archsig/manual/ja/03-bundled-skill.md): 実コードから Atom 定義・Law・ArchMap を構成し、CLI 計算へ接続する製品 SKILL 群。
  - 統合: [archsig-observe](../../tools/archsig/skills/archsig-observe/SKILL.md)
  - 専門: [archsig-spec-check](../../tools/archsig/skills/archsig-spec-check/SKILL.md) / [archsig-diff-check](../../tools/archsig/skills/archsig-diff-check/SKILL.md) / [archsig-test-design](../../tools/archsig/skills/archsig-test-design/SKILL.md) / [archsig-design-explore](../../tools/archsig/skills/archsig-design-explore/SKILL.md) / [archsig-visualize](../../tools/archsig/skills/archsig-visualize/SKILL.md)
  - ヘルプ: [archsig-help](../../tools/archsig/skills/archsig-help/SKILL.md)
  - 共有リファレンス: `skills/_shared/references/`（既存静的解析ツール連携・競合トリアージ手順 [static-analysis-intake.md](../../tools/archsig/skills/_shared/references/static-analysis-intake.md) 等）

## ツール構成

| ツール | 責務 | 主な入口・実装 |
| --- | --- | --- |
| ArchSig（v0.6.x、現行 v0.6.1） | SHIGURE エンジンを搭載し、共通の Atom 定義・Law・ArchMap と問いから、対象・操作・対応・局所構造・診断・修復候補・必要観測を計算する CLI ツール | `tools/archsig/`、[I/O 仕様](archsig_v0_6_0_io/README.md) |

## Sources of truth

| 領域 | 参照先 |
| --- | --- |
| Tooling 編集規律・品質・検証 | [guideline.md](guideline.md) |
| ArchSig v0.6.x I/O 仕様（`archsig/0.6.0`） | [ArchSig v0.6.x I/O 仕様](archsig_v0_6_0_io/README.md) |
| ArchSig v0.6.1 実装 | [実装 README](../../tools/archsig/README.md)、`tools/archsig/` と同ワークスペースの tests |

PRD や設計ノートを恒久仕様として参照しない。実装済み仕様は現行仕様書・ソース・テスト・フィクスチャへ置く。
