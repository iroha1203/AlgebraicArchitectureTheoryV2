# Tool Docs

`docs/tool/` は ArchSig v0.6.0・ArchView・FieldSig の製品コンセプト、仕様（contract）、編集ガイドラインを扱い、各ツールが何を入力して何を計算・生成するかを定める（AAT の数学的主張は [理論本文](../aat/algebraic_geometric_theory/README.md) にある）。

## ArchSig v0.6.0 の入口

- [Tooling 編集ガイドライン](guideline.md): ツールの責務範囲、設計・Rust 品質・ファイル規模とモジュール境界、テストと代表規模ベンチマークの規律。
- [ArchSig 公開用語集](archsig_terminology.md): 外向け文書・同梱 SKILL・CLI のテキスト出力・QA やレビューの報告で使う標準語彙、最小核概念 6 語、独自造語・研究内部記号の言い換え・隔離ルール。
- [ArchSig v0.6.0 製品コンセプト](archsig_v0_6_0_concept.md): 単体完結の検証・設計計算と、前段（言語非依存 SKILL による静的解析連携）・後段（TLA+ 連携）を結ぶハブ構想を含む製品像と設計原則。
- [ArchSig ⇔ TLA+（TLC）双方向連携仕様](archsig_tla_bridge.md): 状態・操作・保存ルールの TLA+ 導出（`tla export`）と TLC 結果・反例トレースの ArchMap 還流（`tla ingest`）の言語非依存規約。
- [ArchSig v0.6.0 I/O 仕様](archsig_v0_6_0_io/README.md): Atom 定義・Law・ArchMap・問い・計算範囲・実行・型付き結果の実装要件。
- [Atom と Law のエンジン設計](archsig_atom_law_engine/README.md): 計算核の設計判断と具体例。
- [ArchSig v0.6.0 実装 README](../../tools/archsig_v0.6.0/README.md): クレート構成、ビルド、CLI 実行、観測補助、テスト手順。
- [同梱 SKILL 群](../../tools/archsig_v0.6.0/manual/ja/03-bundled-skill.md)（統合 [archsig-observe](../../tools/archsig_v0.6.0/skills/archsig-observe/SKILL.md)・専門 [archsig-spec-check](../../tools/archsig_v0.6.0/skills/archsig-spec-check/SKILL.md) / [archsig-diff-check](../../tools/archsig_v0.6.0/skills/archsig-diff-check/SKILL.md) / [archsig-design-explore](../../tools/archsig_v0.6.0/skills/archsig-design-explore/SKILL.md) / [archsig-visualize](../../tools/archsig_v0.6.0/skills/archsig-visualize/SKILL.md)・ヘルプ [archsig-help](../../tools/archsig_v0.6.0/skills/archsig-help/SKILL.md)）: 実コードから Atom 定義・Law・ArchMap を構成し、CLI 計算へ接続する製品 SKILL 群（共有リファレンス `skills/_shared/references/` 配下に言語非依存の既存静的解析ツール連携・競合トリアージ手順 [static-analysis-intake.md](../../tools/archsig_v0.6.0/skills/_shared/references/static-analysis-intake.md) を含む）。

## ツール構成

| ツール | 責務 | 主な入口・実装 |
| --- | --- | --- |
| ArchSig（v0.6.0） | 共通の Atom 定義・Law・ArchMap と問いから、対象・操作・対応・局所構造・診断・修復候補・必要観測を計算する | `tools/archsig_v0.6.0/`、[I/O 仕様](archsig_v0_6_0_io/README.md) |
| ArchView | ArchMap の Atom 構造を可視化し、ArchSig の分析結果を重ねてソース参照へ接続する | `tools/archview/`、[ArchView README](../../tools/archview/README.md) |
| FieldSig | ArchSig の計測出力と開発ワークフローの証拠を、SFT の進化計測入力として読む | `tools/fieldsig/`、[FieldSig README](../../tools/fieldsig/README.md) |

## ArchView

ArchView は、ArchMap だけでコードベース理解を成立させる Atom-native Architecture Atlas であり、次の3責務を持つ。

1. ArchMap の Atom / Context / Cover からアーキテクチャ構造を理解できる形にする。
2. ArchSig が供給した分析結果を同じ幾何上のオーバーレイとして表示する。
3. finding の支持 Atom からソース参照を解決し、file / symbol / line へ到達させる。

ArchView は構造判定・関係・ソース記号・修復提案を独自に生成せず、AAT 構造解析の判定・結論には ArchSig の計算結果を用いる。
現行実装と再構築の差は [ArchView README](../../tools/archview/README.md) に置く。

## Sources of truth

| 領域 | 参照先 |
| --- | --- |
| Tooling 編集規律・品質・検証 | [guideline.md](guideline.md) |
| ArchSig v0.6.0 仕様 | [ArchSig v0.6.0 I/O 仕様](archsig_v0_6_0_io/README.md) |
| ArchSig v0.6.0 実装 | [実装 README](../../tools/archsig_v0.6.0/README.md)、`tools/archsig_v0.6.0/` と同ワークスペースの tests |
| ArchView | [tools/archview/README.md](../../tools/archview/README.md) と UI / E2E tests |
| FieldSig | [tools/fieldsig/README.md](../../tools/fieldsig/README.md)、serialized schema、tests |

PRD や設計ノートを恒久仕様として参照しない。実装済み仕様は現行仕様書・ソース・テスト・フィクスチャへ置く。
