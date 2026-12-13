# 関連研究の比較表

[関連研究の草稿](related.md)で使う比較。原典を読んだ範囲での整理であり、各研究が扱える問題の上限を示すものではない。

| 原典と該当箇所 | 固定するもの | 動かすもの | 求める出力 | 本稿での実装・検査との関係 |
|---|---|---|---|---|
| [Reiter、定理4.4](https://www.cs.ru.nl/P.Lucas/teaching/KeR/reiter.pdf) | 系と観測 | 異常と仮定する部品 | 極小横断集合 | 固定を解く位置に読み替え、C と GV を独立列挙 |
| [Narodytska ら、定義1](https://ijcai.org/Proceedings/2018/0188.pdf) | 充足不能な節集合 | 除く節 | 極小修正集合 | 固定条件だけを外し、元の要求で具体解を再検査 |
| [Marchezan ら、§4.6、アルゴリズム2](https://link.springer.com/article/10.1007/s10270-022-00996-0) | 規則の評価木 | 修復操作 | 修復木 | 許可した操作を二値配置に戻して検査 |
| [Huang と Darwiche、The Complexities of Diagnostic Queries](https://cdn.aaai.org/AAAI/2005/AAAI05-048.pdf) | 事前変換したモデル | 観測 | 診断、最小要素数の診断 | 7編集を引く表を別途全列挙で検算 |
| [Borrelli ら、§2](https://cse.lab.imtlucca.it/~bemporad/publications/papers/jota-mplp.pdf) | 線形計画の構造 | パラメータ | 実行可能領域、最適値、最適解 | 有理数の一次可解性を照合。倍率変更の実装は対象外 |
| [Vidács ら、§I](https://www.inf.u-szeged.hu/~beszedes/research/CR-csmr18wcre21_submission_54.pdf) | 既存のテスト群 | 選ぶ部分集合 | 検出と局所化の評価 | 既存テストを選ぶ代わりに金額を設計。位置は配列添字 |
| [Golovin ら、§3](https://proceedings.neurips.cc/paper/2010/file/1e6e0a04d20f50967c64dac2d639a577-Paper.pdf) | 仮説の分割、分布、テスト | 観測に応じた選択 | 同値類の決定 | 一括テストで答えの割れる観測値を集計 |
| [Lindström、式1.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6E7EE9DAABF64BF4DF713B20C87F7C8F/S0008439500054813a.pdf/on-a-combinatorial-problem-in-number-theory.pdf) | 係数と成分の許容集合 | 重みベクトル | 重み付き和の単射性 | 一次元で総額を最小化。件数から単射性を導く過程を Lean で検査 |
| [O’Shea、命題1とその直後の議論](https://arxiv.org/pdf/1010.5486) | 秤量範囲と天秤 | 分銅の組 | 範囲内の全整数を量る構成 | 正常値を引いた三値の符号と対応。全表現の存在と識別を区別 |
| [Pucel、定義4・5、§4、§5.3](https://homepages.laas.fr/ypencole/papers/pucel_2008_refid82.pdf) | 状態と観測 | 対象の性質 | 修復の前提条件の診断可能性 | 真偽を問う場合と同じ条件。費用最小の編集を得る段階を別に示す |
| [Javdani、式2](https://proceedings.mlr.press/v33/javdani14.pdf) | 仮説と決定領域 | 逐次テスト | 残る仮説を覆う一つの領域 | 共通の有効解を選べる条件との対応。最小解が一つなら分割になる |
| [Bates、定義9](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0226299) | 係数写像 | パラメータ | 係数から識別できる関数 | 有限の全配置と代数モデルの識別性を分ける |
| [Wermelinger、命題6](https://oro.open.ac.uk/1165/1/wermelinger02scp.pdf) | スタイルと再構成規則 | 構成 | 再構成後のスタイル適合性 | 観測で失われる情報と合成条件を別々に判定 |
| [Kretschmer、§4](https://link.springer.com/article/10.1007/s10270-020-00823-4) | 開発者の変更 | 後続の修復 | 元の変更を尊重した修復列 | 要求方向を動かすと以前の可否を保てるかを調べる |
| [Rothermel、§1](https://www.cs.purdue.edu/homes/xyzhang/spring07/Papers/p173-rothermel.pdf) | 旧版・新版と既存テスト | 再実行するテスト | 条件付きで安全なテスト選択 | 第9問の再検査と第6章の入力合成を区別 |
| [Breese、§1](https://www.microsoft.com/en-us/research/wp-content/uploads/1996/03/Decision-Theoretic-Troubleshooting-A-Framework-for-Repair-and-Experiment.pdf) | 故障モデルと費用 | テスト・構成・修復の順序 | 期待修復費用に基づく行為選択 | 事前に決めた一つのテストで全配置に正答する最小総額を求める |
| [Nica、定義6](https://papers.phmsociety.org/index.php/phmconf/article/download/1925/935) | プログラムと変種 | 入力 | 出力の異なる入力 | 修復の異なるすべての対を一つの入力で分離 |
| [Mechtaev、定義1.1](https://discovery.ucl.ac.uk/id/eprint/10088928/1/tosem18.pdf) | テスト | パッチ候補 | 同じ合否を保証する同値類 | 修復前の異なる配置に共通の編集を選ぶ |
| [Lev、§1](https://math.haifa.ac.il/raphy/papers/dissociated.pdf) | 可換群 | 部分集合 | 部分和がすべて異なる条件 | 異常検出に必要な二値列の識別に対応 |
| [Khovanova、pp. 1–2](https://arxiv.org/pdf/1406.3012) | 造幣所ごとの真偽と共通の重さ | 二回の採取枚数 | 真偽を決める最少の硬貨数という問題設定 | 同一の金額列で二経路を読む条件との差 |
| [Appuswamy ら、定理III.6(a)、公開原稿の定理4.8、式18](https://web.eng.ucsd.edu/~massimo/Papers_files/TargetFunctionClasses.pdf) | ネットワーク、有限の入力アルファベットと目的関数 | 線形符号 | 線形計算容量とルーティング容量が一致する条件 | 衝突を別の衝突に変換する発想を比較。整数上の三値の制限が異なる |
| [Mandereau、公開稿定理2.10の証明、定義3.5](https://math-musique.pages.math.unistra.fr/biblioth%C3%A8que/2012%20-%20MANDEREAU%2C%20GHISI%2C%20AMIOT%20-%20Discrete%20Phase%20Retrieval%20in%20Musical%20Structures.pdf) | 距離ごとの打点対数 | 打点集合 | 8マスで3連打の有無が分かれる二組と高次相関の定義 | 二組はともに3マス進めると付録と一致。先頭を区別するかを明示 |
| [Jedrzejewski、p. 5](https://arxiv.org/pdf/1304.6608) | 二点相関 | 16マス6打点の集合 | 回転・反転まで異なる三つの型 | 同じ三型で距離3と7の十分性を再計算 |

## 書誌の候補

1. Raymond Reiter. [A Theory of Diagnosis from First Principles](https://doi.org/10.1016/0004-3702(87)90062-2). Artificial Intelligence 32(1), 57–95, 1987.
2. Nina Narodytska, Nikolaj Bjørner, Maria-Cristina Marinescu, Mooly Sagiv. [Core-Guided Minimal Correction Set and Core Enumeration](https://ijcai.org/proceedings/2018/188). IJCAI 2018, 1353–1361.
3. Luciano Marchezan, Roland Kretschmer, Wesley K. G. Assunção, Alexander Reder, Alexander Egyed. [Generating repairs for inconsistent models](https://doi.org/10.1007/s10270-022-00996-0). Software and Systems Modeling 22, 297–329, 2023.
4. Jinbo Huang, Adnan Darwiche. [On Compiling System Models for Faster and More Scalable Diagnosis](https://cdn.aaai.org/AAAI/2005/AAAI05-048.pdf). AAAI 2005, 300–306.
5. F. Borrelli, A. Bemporad, M. Morari. [Geometric Algorithm for Multiparametric Linear Programming](https://link.springer.com/article/10.1023/B:JOTA.0000004869.66331.5c). Journal of Optimization Theory and Applications 118, 515–540, 2003.
6. László Vidács, Árpád Beszédes, Dávid Tengeri, István Siket, Tibor Gyimóthy. [Test Suite Reduction for Fault Detection and Localization: A Combined Approach](https://doi.org/10.1109/CSMR-WCRE.2014.6747172). CSMR-WCRE 2014, 204–213. [著者の書誌](https://www.inf.u-szeged.hu/~lac/bib/bibtexbrowser.php?bib=sajat.bib&key=Vidacs2014CSMRWCRE)と公開原稿を参照。
7. Daniel Golovin, Andreas Krause, Debajyoti Ray. [Near-Optimal Bayesian Active Learning with Noisy Observations](https://proceedings.neurips.cc/paper_files/paper/2010/hash/1e6e0a04d20f50967c64dac2d639a577-Abstract.html). Advances in Neural Information Processing Systems 23, 2010.
8. Bernt Lindström. [On a Combinatorial Problem in Number Theory](https://doi.org/10.4153/CMB-1965-034-2). Canadian Mathematical Bulletin 8(4), 477–490, 1965.
9. Edwin O’Shea. [Bachet’s Problem: as few weights to weigh them all](https://arxiv.org/abs/1010.5486). arXiv:1010.5486v1, 2010.
10. Xavier Pucel, Louise Travé-Massuyès, Yannick Pencolé. [Another Point of View on Diagnosability](https://doi.org/10.3233/978-1-58603-893-9-151). STAIRS 2008, 151–162.
11. Shervin Javdani, Yuxin Chen, Amin Karbasi, Andreas Krause, Drew Bagnell, Siddhartha Srinivasa. [Near Optimal Bayesian Active Learning for Decision Making](https://proceedings.mlr.press/v33/javdani14.html). AISTATS, PMLR 33, 430–438, 2014.
12. Daniel J. Bates, Jonathan D. Hauenstein, Nicolette Meshkat. [Identifiability and numerical algebraic geometry](https://doi.org/10.1371/journal.pone.0226299). PLoS ONE 14(12), e0226299, 2019.
13. Michel Wermelinger, José Luiz Fiadeiro. [A graph transformation approach to software architecture reconfiguration](https://doi.org/10.1016/S0167-6423(02)00036-9). Science of Computer Programming 44(2), 133–155, 2002.
14. Roland Kretschmer, Djamel Eddine Khelladi, Roberto Erick Lopez-Herrejon, Alexander Egyed. [Consistent change propagation within models](https://doi.org/10.1007/s10270-020-00823-4). Software and Systems Modeling 20, 539–555, 2021.
15. Gregg Rothermel, Mary Jean Harrold. [A Safe, Efficient Regression Test Selection Technique](https://doi.org/10.1145/248233.248262). ACM TOSEM 6(2), 173–210, 1997.
16. John S. Breese, David Heckerman. [Decision-Theoretic Troubleshooting: A Framework for Repair and Experiment](https://arxiv.org/abs/1302.3563). MSR-TR-96-06, 1996. UAI 1996, 124–132.
17. Mihai Nica, Simona Nica, Franz Wotawa. [Using distinguishing tests to reduce the number of fault candidates](https://doi.org/10.36001/phmconf.2010.v2i1.1925). DX 2010, Annual Conference of the PHM Society 2(2), 2010.
18. Sergey Mechtaev, Xiang Gao, Shin Hwei Tan, Abhik Roychoudhury. [Test-Equivalence Analysis for Automatic Patch Generation](https://doi.org/10.1145/3241980). ACM TOSEM 27(4), Article 15, 2018.
19. Vsevolod F. Lev, Raphael Yuster. [On the size of dissociated bases](https://math.haifa.ac.il/raphy/papers/dissociated.pdf). Electronic Journal of Combinatorics 18, P117, 2011.
20. Tanya Khovanova. [Attacking ApSimon's Mints](https://arxiv.org/abs/1406.3012). arXiv:1406.3012v1, 2014.
21. Rathinakumar Appuswamy, Massimo Franceschetti, Nikhil Karamchandani, Kenneth Zeger. [Linear Codes, Target Function Classes, and Network Computing Capacity](https://doi.org/10.1109/TIT.2013.2252052). IEEE Transactions on Information Theory 59(9), 2013.
22. John Mandereau, Daniele Ghisi, Emmanuel Amiot, Moreno Andreatta, Carlos Agon. [Discrete phase retrieval in musical structures](https://doi.org/10.1080/17459737.2011.608820). Journal of Mathematics and Music 5(2), 99–116, 2011.
23. Franck Jedrzejewski, Tom Johnson. [The Structure of Z-related sets](https://arxiv.org/abs/1304.6608). arXiv:1304.6608v1, 2013.

Appuswamy らは[公開原稿の定理4.8の証明（式18）](https://arxiv.org/pdf/1101.0085#page=16)も照合した。版によって番号が異なる。書誌と原稿の確定状況は[調査範囲](README.md)を参照。
