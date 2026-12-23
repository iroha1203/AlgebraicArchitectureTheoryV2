---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Lean 4 証明状況 — AAT"
heading: "Lean 4 証明状況"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "SHIGURE 全7部（第1〜24章・付録A–E、全 221 定理）の Lean 4 形式化状況と、各章の定理対応一覧。"
description: "SHIGURE モノグラフ全7部の Lean 4 形式化状況、ソース集計、公理検査、全 221 定理の章別対応表。"
order: 198
llmsLabel: "Lean 4 Verification Status (JA)"
---

## 各部の対応範囲

| 部 | 章・付録 | 形式化した定理 |
| --- | --- | --- |
| 第I部　Law と意味 | 第1〜3章、付録A | [モデル・理論解釈・貼り合わせ](#part-i) |
| 第II部　実現の族と Law の幾何 | 第4〜6章、付録B | [係数実現・量モデル・モジュライ](#part-ii) |
| 第III部　意味を保つ変更 | 第7〜9章 | [変更・図式補完・持ち上げ](#part-iii) |
| 第IV部　局所変更と修復 | 第10〜13章、付録C | [2方向 descent・アリアドネ・障害・断片](#part-iv) |
| 第V部　輸送と診断 | 第14〜16章、付録D | [厳密輸送・正規化・診断・スペクトル根](#part-v) |
| 第VI部　観測 | 第17〜21章 | [出現同定・部分提示・改訂・十分性・修復](#part-vi) |
| 第VII部　再構成 | 第22〜24章、付録E | [局所再構成・ハンケル実現・一様有限性・変更経路](#part-vii) |

## ソース集計と公理検査

対象は [コミット {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE) の `Formal/SHIGURE/` 配下（補助宣言を含む）。

{% include "lean-counts.njk" %}

- **`sorry` は 0 件**。独自公理は[監査の負例テスト]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34)の 1 件のみ。
- [公理監査]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean)（[監査コマンド]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean)）により、依存公理が `propext`・`Classical.choice`・`Quot.sound` に限られることを全7部で検査済み。

## 各章の定理と Lean 4 形式化（全 {{ theoremIndex.totalTheorems }} 件）

各行から本文の該当節と `Formal/SHIGURE/` の主要な Lean 4 宣言へ移動できる。

{% include "lean-anchors.njk" %}
