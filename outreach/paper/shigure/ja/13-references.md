# 参考文献

本稿で引用した文献、仕様、実装をまとめる。

## 1. 先行理論・仕様・実装

**[RisingSea]** Hiroyuki Nakahata.
*Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction*.
arXiv:2609.27638v1, September 2026.
[arXiv](https://arxiv.org/abs/2609.27638)、[Zenodo](https://zenodo.org/records/22913489)（DOI: 10.5281/zenodo.22913489）。
参照箇所: 序論、第1章、関連研究、結論。

**[SAGA]** Hiroyuki Nakahata.
*SAGA: A Comparison Theorem for Local-to-Global Software Architecture — From Semantic Repair Cohomology to Algebraic-Geometric Descent*.
arXiv:2608.21458v1, August 20, 2026.
[arXiv](https://arxiv.org/abs/2608.21458)。
参照箇所: 序論、関連研究。

**[ArchSig060]** ArchSig v0.6.0.
[GitHub Release v0.6.0](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0)（固定コミット `cdd60d6e4ea338f4f752fc9295c9bf0b7f64e8ee`）。
参照箇所: 第2〜10章の計算・診断・修復・観測選択。

**[EIP4895]** Alex Stokes and Danny Ryan.
*EIP-4895: Beacon chain push withdrawals as operations*.
導入当時の版: [EIPS/eip-4895.md](https://github.com/ethereum/EIPs/blob/b56a299fbad4ee701e6d4cea025096effaf301fa/EIPS/eip-4895.md)。
参照箇所: “System-level operation” および “State transition”（取引後の出金加算と Gwei から wei への換算）。

**[GethPre]** Ethereum, go-ethereum.
EIP-4895 導入直前の版（コミット `2b57a27d9e2865d3a82ab8f57eb1d80e23e1cd3c`）。
[consensus/beacon/consensus.go](https://github.com/ethereum/go-ethereum/blob/2b57a27d9e2865d3a82ab8f57eb1d80e23e1cd3c/consensus/beacon/consensus.go#L318-L330)。
参照箇所: `Beacon.Finalize`（旧版における出金引数の不在）。

**[GethIntro]** Ethereum, go-ethereum.
EIP-4895 導入版（コミット `2a2b0419fb966c54fb86b17bbccea743a45b4d2a`）。
[consensus/beacon/consensus.go](https://github.com/ethereum/go-ethereum/blob/2a2b0419fb966c54fb86b17bbccea743a45b4d2a/consensus/beacon/consensus.go#L328-L370)、
[core/state_processor.go](https://github.com/ethereum/go-ethereum/blob/2a2b0419fb966c54fb86b17bbccea743a45b4d2a/core/state_processor.go#L89-L96)。
参照箇所: `Beacon.Finalize`、`FinalizeAndAssemble`、`StateProcessor.Process`。

**[Hive]** Ethereum Hive.
*Engine API Withdrawals Simulator*.
[simulators/ethereum/engine/suites/withdrawals/tests.go](https://github.com/ethereum/hive/blob/e2595c839552ef340940f82de36096e6f36225f9/simulators/ethereum/engine/suites/withdrawals/tests.go)。
参照箇所: L90–163、L724–758（出金一覧と期待残高の生成、対照条件の照合）。

## 2. 診断・修復・アーキテクチャ進化・テスト設計

**[Appuswamy13]** Rathinakumar Appuswamy, Massimo Franceschetti, Nikhil Karamchandani, and Kenneth Zeger.
*Linear Codes, Target Function Classes, and Network Computing Capacity*.
IEEE Transactions on Information Theory 59(9), 2013.
DOI: [10.1109/TIT.2013.2252052](https://doi.org/10.1109/TIT.2013.2252052)、
[公開本文](https://web.eng.ucsd.edu/~massimo/Papers_files/TargetFunctionClasses.pdf)、
[arXiv 版](https://arxiv.org/pdf/1101.0085#page=16)。
参照箇所: 定理III.6(a)、公開原稿の定理4.8・式18（衝突の変換）。

**[Bates19]** Daniel J. Bates, Jonathan D. Hauenstein, and Nicolette Meshkat.
*Identifiability and numerical algebraic geometry*.
PLoS ONE 14(12), e0226299, 2019.
DOI: [10.1371/journal.pone.0226299](https://doi.org/10.1371/journal.pone.0226299)。
参照箇所: 定義9（係数から識別可能な関数）。

**[Borrelli03]** F. Borrelli, A. Bemporad, and M. Morari.
*Geometric Algorithm for Multiparametric Linear Programming*.
Journal of Optimization Theory and Applications 118, 515–540, 2003.
DOI: [10.1023/B:JOTA.0000004869.66331.5c](https://doi.org/10.1023/B:JOTA.0000004869.66331.5c)、
[著者公開版](https://cse.lab.imtlucca.it/~bemporad/publications/papers/jota-mplp.pdf)。
参照箇所: §2（実行可能パラメータ領域、最適値、最適解の区別）。

**[Breese96]** John S. Breese and David Heckerman.
*Decision-Theoretic Troubleshooting: A Framework for Repair and Experiment*.
UAI 1996, 124–132（MSR-TR-96-06, 1996）。
[公開版](https://www.microsoft.com/en-us/research/wp-content/uploads/1996/03/Decision-Theoretic-Troubleshooting-A-Framework-for-Repair-and-Experiment.pdf)、
[arXiv](https://arxiv.org/abs/1302.3563)。
参照箇所: §1（期待修復費用に基づく行為選択）。

**[Golovin10]** Daniel Golovin, Andreas Krause, and Debajyoti Ray.
*Near-Optimal Bayesian Active Learning with Noisy Observations*.
Advances in Neural Information Processing Systems 23, pp. 766–774, 2010.
[公開版](https://proceedings.neurips.cc/paper/2010/file/1e6e0a04d20f50967c64dac2d639a577-Paper.pdf)。
参照箇所: §3（同値類の決定）。

**[Huang05]** Jinbo Huang and Adnan Darwiche.
*On Compiling System Models for Faster and More Scalable Diagnosis*.
AAAI 2005, 300–306.
[公開版](https://cdn.aaai.org/AAAI/2005/AAAI05-048.pdf)。
参照箇所: “The Complexities of Diagnostic Queries”（モデルの事前変換と最小要素数の診断）。

**[Javdani14]** Shervin Javdani, Yuxin Chen, Amin Karbasi, Andreas Krause, Drew Bagnell, and Siddhartha Srinivasa.
*Near Optimal Bayesian Active Learning for Decision Making*.
AISTATS, PMLR 33, 430–438, 2014.
[公開版](https://proceedings.mlr.press/v33/javdani14.pdf)。
参照箇所: 式2（残る全仮説を覆う決定領域）。

**[Khovanova14]** Tanya Khovanova.
*Attacking ApSimon's Mints*.
arXiv:1406.3012v1, 2014.
[arXiv PDF](https://arxiv.org/pdf/1406.3012)。
参照箇所: pp. 1–2（造幣所問題における二回測定と重みの費用）。

**[Kretschmer21]** Roland Kretschmer, Djamel Eddine Khelladi, Roberto Erick Lopez-Herrejon, and Alexander Egyed.
*Consistent change propagation within models*.
Software and Systems Modeling 20, 539–555, 2021.
DOI: [10.1007/s10270-020-00823-4](https://doi.org/10.1007/s10270-020-00823-4)。
参照箇所: §4（元の変更を尊重した修復列）。

**[Lev11]** Vsevolod F. Lev and Raphael Yuster.
*On the size of dissociated bases*.
Electronic Journal of Combinatorics 18, P117, 2011.
[公開版](https://math.haifa.ac.il/raphy/papers/dissociated.pdf)。
参照箇所: §1（部分和がすべて異なる dissociated set）。

**[Lindstrom65]** Bernt Lindström.
*On a Combinatorial Problem in Number Theory*.
Canadian Mathematical Bulletin 8(4), 477–490, 1965.
DOI: [10.4153/CMB-1965-034-2](https://doi.org/10.4153/CMB-1965-034-2)。
参照箇所: 式1.1（detecting set と重み付き和の単射性）。

**[Marchezan23]** Luciano Marchezan, Roland Kretschmer, Wesley K. G. Assunção, Alexander Reder, and Alexander Egyed.
*Generating repairs for inconsistent models*.
Software and Systems Modeling 22, 297–329, 2023.
DOI: [10.1007/s10270-022-00996-0](https://doi.org/10.1007/s10270-022-00996-0)。
参照箇所: §4.6、アルゴリズム2（評価木に基づく修復木の生成）。

**[Mechtaev18]** Sergey Mechtaev, Xiang Gao, Shin Hwei Tan, and Abhik Roychoudhury.
*Test-Equivalence Analysis for Automatic Patch Generation*.
ACM Transactions on Software Engineering and Methodology 27(4), Article 15, 2018.
DOI: [10.1145/3241980](https://doi.org/10.1145/3241980)、
[公開版](https://discovery.ucl.ac.uk/id/eprint/10088928/1/tosem18.pdf)。
参照箇所: 定義1.1（同じ合否を保証する同値類）。

**[Narodytska18]** Nina Narodytska, Nikolaj Bjørner, Maria-Cristina Marinescu, and Mooly Sagiv.
*Core-Guided Minimal Correction Set and Core Enumeration*.
IJCAI 2018, 1353–1361.
[公開版](https://ijcai.org/Proceedings/2018/0188.pdf)。
参照箇所: 定義1（極小修正集合）。

**[Nica10]** Mihai Nica, Simona Nica, and Franz Wotawa.
*Using distinguishing tests to reduce the number of fault candidates*.
DX 2010, Annual Conference of the PHM Society 2(2), 2010.
DOI: [10.36001/phmconf.2010.v2i1.1925](https://doi.org/10.36001/phmconf.2010.v2i1.1925)。
参照箇所: 定義6（出力の異なる入力による候補絞り込み）。

**[OShea10]** Edwin O’Shea.
*Bachet’s Problem: as few weights to weigh them all*.
arXiv:1010.5486v1, 2010.
[arXiv PDF](https://arxiv.org/pdf/1010.5486)。
参照箇所: 命題1とその直後の議論（三進の分銅構成）。

**[Pucel08]** Xavier Pucel, Louise Travé-Massuyès, and Yannick Pencolé.
*Another Point of View on Diagnosability*.
STAIRS 2008, 151–162.
DOI: [10.3233/978-1-58603-893-9-151](https://doi.org/10.3233/978-1-58603-893-9-151)、
[公開版](https://homepages.laas.fr/ypencole/papers/pucel_2008_refid82.pdf)。
参照箇所: 定義4・5、§4、§5.3（修復の前提条件の診断可能性）。

**[Reiter87]** Raymond Reiter.
*A Theory of Diagnosis from First Principles*.
Artificial Intelligence 32(1), 57–95, 1987.
DOI: [10.1016/0004-3702(87)90062-2](https://doi.org/10.1016/0004-3702(87)90062-2)、
[公開コピー](https://www.cs.ru.nl/P.Lucas/teaching/KeR/reiter.pdf)。
参照箇所: 定理4.4（極小横断集合）。

**[Rothermel97]** Gregg Rothermel and Mary Jean Harrold.
*A Safe, Efficient Regression Test Selection Technique*.
ACM Transactions on Software Engineering and Methodology 6(2), 173–210, 1997.
DOI: [10.1145/248233.248262](https://doi.org/10.1145/248233.248262)、
[公開コピー](https://www.cs.purdue.edu/homes/xyzhang/spring07/Papers/p173-rothermel.pdf)。
参照箇所: §1（条件付きで安全な回帰テスト選択）。

**[Vidacs14]** László Vidács, Árpád Beszédes, Dávid Tengeri, István Siket, and Tibor Gyimóthy.
*Test Suite Reduction for Fault Detection and Localization: A Combined Approach*.
CSMR-WCRE 2014, 204–213.
DOI: [10.1109/CSMR-WCRE.2014.6747172](https://doi.org/10.1109/CSMR-WCRE.2014.6747172)、
[公開原稿](https://www.inf.u-szeged.hu/~beszedes/research/CR-csmr18wcre21_submission_54.pdf)。
参照箇所: §I（検出と局所化の分離評価）。

**[Wermelinger02]** Michel Wermelinger and José Luiz Fiadeiro.
*A graph transformation approach to software architecture reconfiguration*.
Science of Computer Programming 44(2), 133–155, 2002.
DOI: [10.1016/S0167-6423(02)00036-9](https://doi.org/10.1016/S0167-6423(02)00036-9)、
[公開版](https://oro.open.ac.uk/1165/1/wermelinger02scp.pdf)。
参照箇所: 命題6（再構成後のスタイル適合性）。

## 3. 異分野モデル・数学的基礎

**[Aldridge19]** Matthew Aldridge, Oliver Johnson, and Jonathan Scarlett.
*Group Testing: An Information Theory Perspective*.
Foundations and Trends in Communications and Information Theory, 2019（arXiv:1902.06002）。
[arXiv PDF](https://arxiv.org/pdf/1902.06002)。
参照箇所: §1.5（適応的群検査）。

**[Cleve04]** Richard Cleve, Peter Høyer, Ben Toner, and John Watrous.
*Consequences and Limits of Nonlocal Strategies*.
IEEE Conference on Computational Complexity, 2004（arXiv:quant-ph/0404076）。
[arXiv PDF](https://arxiv.org/pdf/quant-ph/0404076)。
参照箇所: §3.3（魔方陣ゲームにおける局所整合と全体矛盾）。

**[Conrad]** Brian Conrad.
*Group cohomology and group extensions*.
Stanford Math 210B Handout.
[公開版](https://math.stanford.edu/~conrad/210BPage/handouts/gpext.pdf)。
参照箇所: §2（可換核の群拡大と2コサイクルによる切断の障害）。

**[Hatcher02]** Allen Hatcher.
*Algebraic Topology*.
Cambridge University Press, 2002.
[著者公開版](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=35)。
参照箇所: Proposition 1.30（被覆のホモトピー持ち上げと経路持ち上げ）。

**[Jedrzejewski13]** Franck Jedrzejewski and Tom Johnson.
*The Structure of Z-related sets*.
arXiv:1304.6608v1, 2013.
[arXiv PDF](https://arxiv.org/pdf/1304.6608)。
参照箇所: p. 5（二点相関が一致し回転・反転まで異なる16マス6打点の三型）。

**[Kozen]** Dexter Kozen.
*Partial Automata and Finitely Generated Congruences: An Extension of Nerode’s Theorem*.
In *Logical Methods: In Honor of Anil Nerode’s Sixtieth Birthday*, Birkhäuser, pp. 490–511, 1993.
[公開版](https://www.cs.cornell.edu/kozen/Papers/anil.pdf#page=2)。
参照箇所: §1（語の続きによる右不変な同値関係と Myhill–Nerode の定理）。

**[Leanos11]** Jesús Leaños, Rutilo Moreno, and Luis M. Rivera-Martínez.
*On the number of mth roots of permutations*.
arXiv:1005.1531v4, 2011.
[arXiv PDF](https://arxiv.org/pdf/1005.1531#page=7)。
参照箇所: Theorem 3（巡回の個数による置換のべき根の存在条件）。

**[Mandereau11]** John Mandereau, Daniele Ghisi, Emmanuel Amiot, Moreno Andreatta, and Carlos Agon.
*Discrete phase retrieval in musical structures*.
Journal of Mathematics and Music 5(2), 99–116, 2011.
DOI: [10.1080/17459737.2011.608820](https://doi.org/10.1080/17459737.2011.608820)、
[公開稿](https://math-musique.pages.math.unistra.fr/biblioth%C3%A8que/2012%20-%20MANDEREAU%2C%20GHISI%2C%20AMIOT%20-%20Discrete%20Phase%20Retrieval%20in%20Musical%20Structures.pdf)。
参照箇所: 公開稿定理2.10の証明、定義3.5（8マスで3連打の有無が分かれる二組と高次相関）。

**[OBryant04]** Kevin O’Bryant.
*A Complete Annotated Bibliography of Work Related to Sidon Sequences*.
Electronic Journal of Combinatorics, Dynamic Survey DS11, 2004（arXiv:math/0407117）。
[arXiv PDF](https://arxiv.org/pdf/math/0407117#page=7)。
参照箇所: §3.5（二次剰余を用いる Erdős–Turán の Sidon 集合の構成、系10.11）。

**[Quattoni17]** Ariadna Quattoni, Xavier Carreras, and Matthias Gallé.
*A Maximum Matching Algorithm for Basis Selection in Spectral Learning*.
AISTATS, PMLR 54, 1477–1485, 2017.
[公開版](https://proceedings.mlr.press/v54/quattoni17a/quattoni17a.pdf#page=2)。
参照箇所: p. 1478（Hankel 行列の階数を保つ部分行列の選択）。

**[Ramanujan19]** Srinivasa Ramanujan.
*A proof of Bertrand’s postulate*.
Journal of the Indian Mathematical Society 11, 181–182, 1919.
[公開版](https://ramanujan.sirinudi.org/Volumes/published/ram24.html)。
参照箇所: $`n < p \le 2n`$ の素数の存在（系10.11）。

**[Stacks]** The Stacks Project Authors.
*The Stacks Project*.
[https://stacks.math.columbia.edu](https://stacks.math.columbia.edu)。
参照箇所:
- Tor groups and flatness, [Tag 00LY](https://stacks.math.columbia.edu/tag/00LY), Lemma 10.75.2（短完全列から得る Tor の長完全列、9.6節）。
- Regular local rings, [Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ), Lemma 10.106.3（極大イデアルの極小生成系、命題10.4）。
- Regular sequences, [Tag 02JN](https://stacks.math.columbia.edu/tag/02JN), Lemma 10.104.2（余次元と正則列、命題10.4）。
- Koszul complexes, [Tag 09CC](https://stacks.math.columbia.edu/tag/09CC), Lemma 15.31.7（Koszul 複体の第一ホモロジー消滅と正則列、命題10.4）。
