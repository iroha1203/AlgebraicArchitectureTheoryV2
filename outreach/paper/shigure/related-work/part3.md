# 第III部の比較と証明に用いる文献

[第8章のリズム](08-rhythm.md)に加えて、問いの設定を借りた箇所と、証明で用いた結果を区別する。章内での導出は、既知の一般的な方法の新規性を主張するものではない。

| 文献・参照箇所 | 先行研究の設定・結果 | 本稿での使い方 |
|---|---|---|
| Matthew Aldridge, Oliver Johnson, Jonathan Scarlett. [Group Testing: An Information Theory Perspective](https://arxiv.org/pdf/1902.06002), 2019, §1.5 | 検査結果に応じて次の検査を選ぶ群検査 | 8.4節では剰余を読み、二手目に使える押し方を初手の読みごとに比較する。群検査の検査回数の上限は使わない |
| Ariadna Quattoni, Xavier Carreras, Matthias Gallé. [A Maximum Matching Algorithm for Basis Selection in Spectral Learning](https://proceedings.mlr.press/v54/quattoni17a.html), AISTATS, PMLR 54, 1477–1485, 2017, [p. 1478](https://proceedings.mlr.press/v54/quattoni17a/quattoni17a.pdf#page=2) | Hankel 行列の階数を保つ部分行列の選択 | 8.5節では次元上限を仮定し、可逆な三行三列を指定して有理数で計算する。基底探索の性能比較は行わない |
| Richard Cleve, Peter Høyer, Ben Toner, John Watrous. [Consequences and Limits of Nonlocal Strategies](https://arxiv.org/pdf/quant-ph/0404076), 2004, §3.3 | 三行三列で、一行または一列と、その中の一マスの回答を照合する | 9.4節では五行五列の行と列を照合する。司会から片方への合図がある決定的な戦略を調べる |
| The Stacks Project Authors. [Tor groups and flatness](https://stacks.math.columbia.edu/tag/00LY), Tag 00LY, Lemma 10.75.2 | 短完全列から得る Tor の長完全列 | 9.6節で二イデアルの共通部分を積で割った表示を導く。次数1と新要求の比較は斉次線形式から出発する |
| Allen Hatcher. [Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=35), Cambridge University Press, 2002, Proposition 1.30 | 被覆のホモトピー持ち上げと経路持ち上げ | 10.4節で円周上の経路に連続な偏角を取る。四位置の符号は内積から別に計算する |
| Brian Conrad. [Group cohomology and group extensions](https://math.stanford.edu/~conrad/210BPage/handouts/gpext.pdf), Math 210B, §2 | 可換核の群拡大と2コサイクル | 10.5節で可換な核の場合の切断を説明する。非可換な核での判定は命題10.3から直接得る |
| Jesús Leaños, Rutilo Moreno, Luis M. Rivera-Martínez. [On the number of mth roots of permutations](https://arxiv.org/pdf/1005.1531#page=7), arXiv:1005.1531v4, 2011, Theorem 3 | 巡回の個数によるべき根の存在条件。原稿では Knopfmacher と Warlimont に帰属 | 系10.4で互換だけの場合を直接証明し、駅の回転を保つ演出に適用する |
| Dexter Kozen. [Partial Automata and Finitely Generated Congruences: An Extension of Nerode’s Theorem](https://www.cs.cornell.edu/kozen/Papers/anil.pdf#page=2), §1 | 語の続きによる同値関係と有限オートマトンの対応 | 10.8節では現在位置を既知とし、続きの履歴を付けると答えが異なる二つの過去を区別する。木に関する拡張は使わない |

第8章の三進表示の分類で使った一のべき根の和、第9章の線形関数の延長、第10章の木の外の辺による閉路の表示は、それぞれ本文で必要な形を導いた。時計の最小設計、担当をまたぐ比較、出金の版の差を読む設計について、文献全体に対する初出性は主張しない。

## 交差の条件と変更幅

- [The Stacks Project Authors, Lemma 10.106.3](https://stacks.math.columbia.edu/tag/00NQ)。命題10.2bで正則局所環の極大イデアルの極小生成系を用いる。
- [The Stacks Project Authors, Lemma 15.31.7](https://stacks.math.columbia.edu/tag/09CC)。命題10.2bで Koszul 複体の第一ホモロジーの消滅と正則列を結ぶ。
- [The Stacks Project Authors, Lemma 10.104.2](https://stacks.math.columbia.edu/tag/02JN)。命題10.2bで余次元と正則列を結ぶ。
- [S. Ramanujan, A proof of Bertrand’s postulate, Journal of the Indian Mathematical Society 11 (1919), 181–182](https://ramanujan.sirinudi.org/Volumes/published/ram24.html)。系10.9で n より大きく 2n 以下の素数を選ぶ。
