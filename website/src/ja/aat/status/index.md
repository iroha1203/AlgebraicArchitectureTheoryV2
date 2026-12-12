---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Lean 4 証明状況 — AAT"
heading: "Lean 4 証明状況"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "SHIGURE の各部に対応する Lean モジュールと、証明の検査や公理の確認方法を紹介する。"
description: "SHIGURE モノグラフの Lean 4 形式化の範囲、ソース集計、公理監査。"
order: 198
llmsLabel: "Lean 4 Verification Status (JA)"
---

## 各部の形式化の範囲

Lean カーネルは、明記された仮定のもとで証明が宣言の型を満たすことを検査する。[宣言索引](../formal-anchors/)では、本文の節と対応する Lean 宣言、公理監査の登録行を例示している。

| 部 | 章・付録 | Lean ソース |
| --- | --- | --- |
| 第I部　Law と意味 | 第1〜3章、付録A | [モデル・理論解釈・貼り合わせ](../formal-anchors/#part-i) |
| 第II部　実現の族と Law の幾何 | 第4〜6章、付録B | [係数実現・量モデル・モジュライ](../formal-anchors/#part-ii) |
| 第III部　意味を保つ変更 | 第7〜9章 | 形式化進行中。[変更・図式補完・持ち上げ](../formal-anchors/#part-iii) |
| 第IV部　局所変更と修復 | 第10〜13章、付録C | この版には第IV部専用のモジュールなし |
| 第V部　輸送と診断 | 第14〜16章、付録D | この版には第V部専用のモジュールなし |
| 第VI部　観測 | 第17〜21章 | この版には第VI部専用のモジュールなし |
| 第VII部　再構成 | 第22〜24章、付録E | この版には第VII部専用のモジュールなし |

## ソースの集計

[コミット {{ leanIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ leanIndex.revision }}/Formal/SHIGURE) の `Formal/SHIGURE/` 配下にある `.lean` ファイルを集計した。直下には `Part3.lean` と監査のテストも含む。

{% include "lean-counts.njk" %}

コメント・行頭の空白・属性・修飾子を除き、`theorem`、`lemma` で始まる行を「定理・補題」、`def`、`structure`、`inductive`、`class`、`abbrev` で始まる行を「定義等」に数えた。補助宣言を含むため、本文の一つの定理に複数の宣言が対応することがある。

## 公理の検査

[監査コマンド]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean)は依存先を再帰的にたどり、使われる公理が `propext`、`Classical.choice`、`Quot.sound` に限られることを検査する。[監査の入口]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean)が主題別の検査を読み込む。対象ソースの `sorry` は0件。独自公理の宣言は1件で、禁止した依存を監査が拒否することを確かめる[テスト用の宣言]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34)である。

## 証明と計算結果

数学の証明は仮定のもとで結論を導く。[ArchSig](../../archsig/) は与えられたデータと問いに対して `established`、`refuted`、`undetermined` のいずれかを返す。未観測の値への依存、補完ファイバーが空の場合、適用条件外、計算上限超過などで判定が定まらないことがある。計測値の 0 は、測定によって得られた数値として区別する。
