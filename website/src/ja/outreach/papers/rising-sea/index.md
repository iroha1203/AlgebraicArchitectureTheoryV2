---
layout: paper.njk
lang: ja
paperSlug: rising-sea
paperTitle: "Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction"
paperShortTitle: "Rising Sea 基礎論文（arXiv:2609.27638）"
title: "Rising Sea 基礎論文 — 代数的アーキテクチャ論の基礎 | iroha1203.dev"
description: "arXiv:2609.27638v1 / Zenodo DOI: 10.5281/zenodo.22913488。Atom と Law から貼り合わせ・Čech 障害・解像度不変性・輸送・主再構成定理までを構築した 285 頁の AAT 基礎論文。"
paperAbstract: "Atom と Law から代数的アーキテクチャ論（AAT）の基礎を構築した 285 頁の論文。貼り合わせ、Čech 障害、診断の解像度不変性（Atlas 定理）、完全変更に沿った輸送、経路比較、レンズ・プロトコル意味論の符号化、そして完全幾何の圏と局所モデルの圏の同値を与える主再構成定理までを定式化し、付録に対応する Lean 4 宣言一覧を収録。"
venueBadge: "arXiv · 2609.27638v1"
dateStr: "2026-09-23"
subjects: "cs.SE · cs.PL · 285頁 · CC BY 4.0"
arxivId: "2609.27638v1"
arxivUrl: "https://arxiv.org/abs/2609.27638v1"
zenodoDoi: "10.5281/zenodo.22913488"
zenodoUrl: "https://doi.org/10.5281/zenodo.22913488"
ogImage: "/assets/outreach/ogp-paper-rising-sea.png"
ogImageWidth: 1200
ogImageHeight: 630
katex: true
order: 13
bibtex: |
  @misc{nakahata2026risingsea,
    title={Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction},
    author={Nakahata, Hiroyuki},
    year={2026},
    month={sep},
    eprint={2609.27638},
    archivePrefix={arXiv},
    primaryClass={cs.SE},
    doi={10.5281/zenodo.22913488},
    url={https://arxiv.org/abs/2609.27638v1}
  }
---

## 要旨

AI がソフトウェアの変更を大量に生成するなか、変更が何を保ち、局所的な整合性がどこで全体へ拡張できず、どの選択肢が残るかを判定する重要性が増している。本論文は、型付きの原始的事実である Atom と、対象が満たすべき方程式である Law から、Algebraic Architecture Theory（AAT）の基礎を構成する。何を構造として読み、どの操作と法則を保つかという選択を reading として明示し、それに相対的な対象と構造保存射を定める。有限の Atom 族から、操作で閉じた core と、site・係数を備えた幾何を構成する。

本論文は、貼り合わせ、診断、輸送、変更の分類、再構成の五つの判定を扱う。到達点となる再構成定理は、完全幾何とその全構造保存射の圏が、原始データと、独立に定めた整合条件による局所モデルの圏と同値になることを示す。対象は同型を除いて回復され、固定した両端間の射は一意に回復される。これにより、分担して書かれた局所記述から、全体の構造とその変更を組み立てられる。

これらの判定を支えるため、局所状態の貼り合わせを妨げる一次の Čech 障害類を構成する。補正の torsor 構造と層の条件の下で、その零性は大域状態の存在と同値になり、修復意味論との比較に必要な条件の下で、大域的修復の存在とも対応する。Law の評価を保つ解像度・被覆・係数の変更に沿って診断を比較し、一次コホモロジーが保たれる条件を与える。両解像度が adequate となるすべての有限 Law 族に対する不変性は、計算可能な有限データが与えられれば判定できる。

exact な変更に沿う輸送は普遍性で特徴づけられ、exact な pointed pullback 平方では基底変換と可逆な比較で交換する。同じ平方・有限比較図式・幾何から生成した二経路の比較は、可逆な比較と冪等正規化に分解される。観測だけで比較の保存を判定できる条件と、適合する持ち上げ全体の分類を与える。

独立に定めた lens（モデル同期）とプロトコルの意味論をこの体系に格納し、法則の成立の同値と、意味保存射と型付き射の一対一対応を示す。この対応を通じて、共通の定理から操作を保つ変更の分類と個数、および有限な表からの射の一意な延長を得る。本文の結果に対応する Lean 宣言は付録に示す。


## 目次

- **序論**
- **準備と記法**
- **第 1 章**　相対的アーキテクチャの構成
- **第 2 章**　Law の幾何と局所整合性
- **第 3 章**　標準解像度と診断不変性
- **第 4 章**　輸送と合成の整合性
- **第 5 章**　基底変換と生成比較
- **第 6 章**　冪等正規化と実現
- **第 7 章**　比較を保つ変更と情報
- **第 8 章**　表示と局所再構成
- **Related Work** / **結論と今後の方向** / **文献**
- **付録 A**　Lean 形式化との対応
- **付録 B**　リポジトリと Lean のビルド
- **付録 C**　AI 利用の開示
