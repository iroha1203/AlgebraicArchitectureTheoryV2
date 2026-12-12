---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Formal Anchors 監査索引 — AAT"
heading: "Formal Anchors 監査索引"
eyebrow: "AAT // FORMAL ANCHORS"
abstract: "本文の節から、関連する Lean 宣言と公理監査の登録行をたどる。"
description: "SHIGURE の定義・定理の例と、対応する Lean 4 ソースおよび公理監査へのリンク。"
order: 199
llmsLabel: "AAT Formal Anchors Audit Index (JA)"
---

各行には、その節に関連する例・定義・定理の一つを掲載した。宣言名からは[コミット {{ leanIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ leanIndex.revision }}/Formal/SHIGURE) のソースを、登録行からは `#shigure_assert_standard_axioms_of` の対象リストを開ける。どの仮定から何が従うかは、リンク先の宣言で確認できる。

{% include "lean-anchors.njk" %}

## 第IV部以降

数学本文では[局所変更と修復](../ch10-descent-of-realizations-and-changes/)、[輸送と比較](../ch14-transport-along-readings/)、[観測](../ch17-occurrence-identity/)、[再構成](../ch22-reconstruction-from-local-models/)へと進む。部ごとの形式化の範囲は[証明状況](../status/)にまとめた。
