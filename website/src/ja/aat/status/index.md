---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Lean 4 証明状況 — AAT"
heading: "Lean 4 証明状況"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "Formal/SHIGURE/ における SHIGURE モノグラフの Lean 4 機械検査状況。カーネル検査済みの証明と、数学本文で証明済み・Lean 形式化待ちの領域を明確に区別する。"
description: "代数的アーキテクチャ論（SHIGURE）の Formal/SHIGURE/ における Lean 4 形式化状況・公理監査・主張区分の実測サマリ。"
order: 198
llmsLabel: "Lean 4 Verification Status (JA)"
---

SHIGURE モノグラフの Lean 4 機械検査証明はリポジトリの `Formal/SHIGURE/` に格納されている。主張範囲の規律に従い、**Lean 4 カーネル検査済みの証明**、**数学本文で証明済み・Lean 形式化待ちの領域（future proof obligations）**、および **ツール実行結果** を明確に区別して記録する。

## 実測スナップショット（`Formal/SHIGURE/`）

`Formal/SHIGURE/` のソースツリーから直接集計した数値は以下の通りである。

| 項目 | 数値 | 補足 |
| --- | --- | --- |
| `.lean` ソースファイル総数 | **2,583** | ルート (4) + `AxiomAudit/` (56) + `Part1/` (114) + `Part2/` (710) + `Part3/` (1,699) |
| `theorem` / `lemma` 宣言数 | **17,987** | Part 1: 1,874 · Part 2: 5,985 · Part 3: 10,065 · ルート/監査: 63 |
| `def` / `structure` / `inductive` / `class` / `abbrev` | **15,447** | Part 1: 1,542 · Part 2: 4,699 · Part 3: 9,201 · ルート: 5 |
| `sorry` 出現数 | **0** | 全 2,583 ファイルに未完の証明穴なし |
| 独自 `axiom` 宣言数 | **0** | 標準公理のみを使用 |
| 公理監査モジュール（`Formal/SHIGURE/AxiomAudit/`） | **56** | `Formal/SHIGURE/AxiomAudit.lean` で統合監査 |

## 標準公理限定カーネル監査

`Formal/SHIGURE/AssertStandardAxioms.lean` はエラボレーションコマンド `#shigure_assert_standard_axioms_only` を定義する。このコマンドは監査対象宣言の推移的なカーネル依存関係（private 宣言および import 元定理の証明本体を含む）をすべて辿り、Lean 4 の標準 3 公理以外の依存をエラーとして拒絶する。

- `propext`（命題外延性）
- `Classical.choice`（古典選択公理）
- `Quot.sound`（商の健全性）

最上位エントリポイント `Formal/SHIGURE/AxiomAudit.lean` は `Formal/SHIGURE/AxiomAudit/` 配下の全 56 モジュールを import し、`#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit` を実行する。

## モノグラフ部別の形式化状況

| 部 | 章 | 形式化状況 | `Formal/SHIGURE/` 対応領域 | ファイル数 / 定理数 |
| --- | --- | --- | --- | --- |
| **第I部** · Lawと意味の基礎 | 第1–3章、付録A | **Lean 4 カーネル検査済み** | `Formal/SHIGURE/Part1/` | 114 files · 1,874 theorems |
| **第II部** · 実現の族とLawの幾何 | 第4–6章、付録B | **Lean 4 カーネル検査済み** | `Formal/SHIGURE/Part2/` | 710 files · 5,985 theorems |
| **第III部** · 意味を保つ変更の全体 | 第7–9章 | **Lean 4 カーネル検査済み** | `Formal/SHIGURE/Part3/` + `Part3.lean` | 1,699 files · 10,065 theorems |
| **第IV部** · 局所変更・修復・障害 | 第10–13章、付録C | **数学本文で証明済み · Lean 形式化待ち** | *（Part III に条件付き修復・多項式実現の有効 descent・図式補完の先行形式化を含む）* | — |
| **第V部** · 輸送・比較・診断 | 第14–16章、付録D | **数学本文で証明済み · Lean 形式化待ち** | *（Part III に原始比較・基底変換輸送・比較同値の先行形式化を含む）* | — |
| **第VI部** · 観測と必要情報 | 第17–21章 | **数学本文で証明済み · Lean 形式化待ち** | — | — |
| **第VII部** · 再構成と有限決定 | 第22–24章、付録E | **数学本文で証明済み · Lean 形式化待ち** | *（Part II に最小実現の鋭さと入出力語の先行形式化を含む）* | — |

> **主張範囲の規律：** 「数学本文で証明済み · Lean 形式化待ち」の部は `docs/aat/algebraic_geometric_theory/` に完全な数学証明を持つが、`Formal/SHIGURE/` における独立した Part IV–VII モジュールは今後の形式化課題である。また、ArchSig（`tools/archsig/`）の計算出力は Rust SHIGURE エンジンによる有限領域での実行結果であり、Lean カーネル証明とは区別される。

## 主張の三区分

1. **Lean 4 カーネル検査済み（`Formal/SHIGURE/`）** ―― `sorry` ゼロ・標準 3 公理（`propext`, `Classical.choice`, `Quot.sound`）のみで Lean 4 カーネルを通過した形式証明。具体的なモジュール・宣言アンカーは [Formal Anchors 監査索引](../formal-anchors/) を参照。
2. **数学本文で証明済み（`docs/aat/algebraic_geometric_theory/`）** ―― 自立した全 7 部の数学正典内で証明済みであり、`Formal/SHIGURE/` へ未移植の項目は将来の形式化課題として管理される。
3. **エンジン実行結果（`tools/archsig/`）** ―― Rust SHIGURE エンジンによる検証・診断・修復探索の計算結果（`established` / `refuted` / `undetermined`）。未観測（`undetermined`）と計測結果 0 を厳格に区別する。

## 関連ページ

- モジュールと宣言名の対応表：[Formal Anchors 監査索引](../formal-anchors/)
- モノグラフ全体：[代数的アーキテクチャ論（SHIGURE）概要](../)
- カーネル検査済みの部：[第I部](../ch01-atoms-laws-theories/) · [第II部](../ch04-coefficient-realizations/) · [第III部](../ch07-semantic-changes-and-composition/)
