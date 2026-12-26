---
layout: paper.njk
lang: ja
paperSlug: saga
paperTitle: "SAGA: A Comparison Theorem for Local-to-Global Software Architecture"
paperShortTitle: "SAGA 論文（arXiv:2608.21458）"
title: "SAGA 比較定理論文 — 局所整合から大域整合への障害 | iroha1203.dev"
description: "arXiv:2608.21458 / Zenodo DOI: 10.5281/zenodo.21603761。修復のコホモロジーと方程式の Čech コホモロジーの一致を Lean 4 で証明し、train-ticket で実測した論文。"
paperAbstract: "修復の言葉で測る障害と方程式の言葉で測る障害が同じコホモロジー類になる比較定理（SAGA 比較定理）を Lean 4 で機械検査証明し、実在マイクロサービス train-ticket（42サービス）で非零障害の検出から修復後の消失までを再現可能に計測した最初の論文。"
venueBadge: "arXiv · 2608.21458"
dateStr: "2026-08-20"
subjects: "cs.SE · CC BY 4.0 · DOI: 10.5281/zenodo.21603761"
arxivId: "2608.21458"
arxivUrl: "https://arxiv.org/abs/2608.21458"
zenodoDoi: "10.5281/zenodo.21603761"
zenodoUrl: "https://doi.org/10.5281/zenodo.21603761"
ogImage: "/assets/outreach/ogp-paper-saga.png"
ogImageWidth: 1200
ogImageHeight: 630
katex: true
order: 15
bibtex: |
  @misc{nakahata2026saga,
    title={SAGA: A Comparison Theorem for Local-to-Global Software Architecture},
    author={Nakahata, Hiroyuki},
    year={2026},
    month={aug},
    eprint={2608.21458},
    archivePrefix={arXiv},
    primaryClass={cs.SE},
    doi={10.5281/zenodo.21603761},
    url={https://arxiv.org/abs/2608.21458}
  }
---

## 要旨

ソフトウェアアーキテクチャでは、個々のサービスが自身の規約を守り、隣接するサービス間の受け渡しもそれぞれ成立しているのに、システムを一周したときにだけ現れる意味の不整合が残ることがある。本論文は、この局所的な正しさと大域的な正しさの隔たりを測る二つのコホモロジーを独立に構成し、両者の一致を証明する。第一は「修復」の言葉による構成で、各局所文脈で許される意味的修復の選択肢とその同値関係から係数 $M_{\mathrm{sem}}$ を作る。第二は「方程式」の言葉による構成で、アーキテクチャの制約を連立方程式系として組織し、その障害イデアルによる商係数 $Q_E$ を作る。ソフトウェアアーキテクチャを代数幾何として構成する理論 Algebraic Architecture Theory（AAT）の選ばれた有限被覆 $\mathcal{U}$ 上、局所データを対応させる有限個の選択条件の下で、比較写像は同型

$$H^1_{\mathrm{sem}}(\mathcal{U}) \cong \check{H}^1(\mathcal{U}, Q_E)$$

と剰余類の対応を誘導する。これを **SAGA 比較定理** と呼ぶ。修復の言葉で測った障害と方程式の言葉で測った障害は同じコホモロジー類であり、意味論的な診断と幾何的な計算は双方向に翻訳できる。さらに修復状態の族が層条件を満たすとき、大域的修復の存在は両側の障害類の消滅と同値である。

本論文はこの成果を、比較定理の数学的証明（第 3〜5 章）、リリース時点の Lean 形式化ステータス（第 6 章）、実在のオープンソースマイクロサービスシステムに対して計測ツール ArchSig が非零障害の計測から修復後の消滅までを再現可能に一周する診断（第 7 章）の三層で提示する。三層は同じリリース識別子を参照し、各主張から一次証拠へ到達できる。これにより、サービス単位の検証では捉えられない一周不整合に対して、証明された数学、機械検証のステータス、再現可能な計測が連結した診断の経路が得られる。


## 目次

- **1.** Introduction
- **2.** The AAT Approach
- **3.** AAT Foundations for SAGA
- **4.** Semantic Repair and Equation-Generated Geometry
- **5.** The SAGA Comparison Theorem
- **6.** Lean Formalization Status
- **7.** ArchSig: Executable SAGA Diagnosis
- **8.** Related Work
- **9.** Discussion and Research Outlook
- **10.** Conclusion
- **Appendix A.** 仮定の帰属（どの証明が何を消費するか）
- **Appendix B.** Lean source 対応（declaration・label・source file）
- **Appendix C.** ArchSig case study の測定契約と監査面
