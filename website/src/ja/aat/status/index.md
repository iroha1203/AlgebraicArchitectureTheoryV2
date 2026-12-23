---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Lean 4 証明状況 — AAT"
heading: "Lean 4 証明状況"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "SHIGURE 全7部（第1〜24章・付録A–E、全 221 定理・命題・系・補題）の Lean 4 形式化状況、ソース集計、公理検査、および章ごとの定理対応索引。"
description: "SHIGURE モノグラフ全7部の Lean 4 形式化状況、ソース集計、公理検査、全 221 定理の章別対応表。"
order: 198
llmsLabel: "Lean 4 Verification Status (JA)"
---

## 各部の形式化の範囲

Lean カーネルは、明記された仮定のもとで証明が宣言の型を満たすことを検査する。全7部（第1〜24章・付録A–E）の番号付き定理・命題・系・補題 **全 {{ theoremIndex.totalTheorems }} 件**を `Formal/SHIGURE/` 配下で形式化している。

| 部 | 章・付録 | 形式化した定理 |
| --- | --- | --- |
| 第I部　Law と意味 | 第1〜3章、付録A | [モデル・理論解釈・貼り合わせ](#part-i) |
| 第II部　実現の族と Law の幾何 | 第4〜6章、付録B | [係数実現・量モデル・モジュライ](#part-ii) |
| 第III部　意味を保つ変更 | 第7〜9章 | [変更・図式補完・持ち上げ](#part-iii) |
| 第IV部　局所変更と修復 | 第10〜13章、付録C | [2方向 descent・アリアドネ・障害・断片](#part-iv) |
| 第V部　輸送と診断 | 第14〜16章、付録D | [厳密輸送・正規化・診断・スペクトル根](#part-v) |
| 第VI部　観測 | 第17〜21章 | [出現同定・部分提示・改訂・十分性・修復](#part-vi) |
| 第VII部　再構成 | 第22〜24章、付録E | [局所再構成・ハンケル実現・一様有限性・変更経路](#part-vii) |

## ソースの集計

[コミット {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE) の `Formal/SHIGURE/` 配下にある `.lean` ファイルを集計した。直下には `Part3.lean`〜`Part7.lean` と監査のテストも含む。

{% include "lean-counts.njk" %}

コメント・行頭の空白・属性・修飾子を除き、`theorem`、`lemma` で始まる行を「定理・補題」、`def`、`structure`、`inductive`、`class`、`abbrev` で始まる行を「定義等」に数えた。補助宣言を含むため、本文の一つの定理に複数の宣言が対応することがある。

## 公理の検査

[監査コマンド]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean)は依存先を再帰的にたどり、使われる公理が `propext`、`Classical.choice`、`Quot.sound` に限られることを検査する。[監査の入口]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean)が全7部の主題別検査を読み込む。対象ソースの `sorry` は0件。独自公理の宣言は1件で、禁止した依存を監査が拒否することを確かめる[テスト用の宣言]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34)である。

## 証明と計算結果

数学の証明は仮定のもとで結論を導く。[ArchSig](../../archsig/) は与えられたデータと問いに対して `established`、`refuted`、`undetermined` のいずれかを返す。未観測の値への依存、補完ファイバーが空の場合、適用条件外、計算上限超過などで判定が定まらないことがある。計測値の 0 は、測定によって得られた数値として区別する。

## 各章の定理と Lean 4 形式化の対応（全 {{ theoremIndex.totalTheorems }} 件）

各行では、本文の番号付き定理・命題・系・補題と、[コミット {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE) の `Formal/SHIGURE/` における主要な Lean 4 宣言を対応づけている。右列は、その章の形式化で当該結果に関わる Lean ファイル数を示す。

{% include "lean-anchors.njk" %}
