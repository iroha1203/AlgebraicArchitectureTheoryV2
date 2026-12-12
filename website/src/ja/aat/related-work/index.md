---
layout: research.njk
lang: ja
navSection: aat
monographLayout: true
katex: true
title: "関連研究と新規性 — AAT"
heading: "関連研究と新規性"
eyebrow: "AAT // POSITIONING & LITERATURE"
abstract: "代数的アーキテクチャ論（SHIGURE）を、institution・層の意味論・contextuality・抽象解釈・関手的データ移送・双方向 lens・Lawvere/sketch 表現の先行研究と比較し、固有の構成と帰結を位置づける。"
description: "代数的アーキテクチャ論（AAT / SHIGURE）と代数的仕様・層の意味論・抽象解釈・データ移送・lens・sketch 等の関連研究との比較および新規性の整理。"
order: 197
llmsLabel: "AAT: Related Work and Novelty (JA)"
---

AAT（代数的アーキテクチャ論）は、**Atom** と **Law** から相対的なアーキテクチャを構成する純粋数学の理論である。reading と文脈に相対的な意味の対象と構造保存射を定め、実現の幾何、変更と修復、輸送と比較、障害、観測と必要情報、および局所再構成と有限決定を展開する。以下では、代数的仕様、層の意味論、抽象解釈、データ移送、双方向変換、表示と再構成の六つの領域を対象・仮定・射・結論の観点から比較し、AAT 固有の構成と帰結を位置づける。

## 1. 仕様とアーキテクチャの意味論

仕様の記述を変えたとき、その意味も対応して変わる必要がある。**Goguen と Burstall の institution**（[GB92, §2.1, 定義1](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf)）は、この関係を論理に依存せずに定める。署名、文、モデルの圏、充足関係を備え、署名の変更に沿う文の翻訳とモデルの還元が充足関係を保つことを要求し、署名の余極限から理論の余極限を構成する（[GB92, 定理11, p. 108](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf)）。

部品の接続を対象とすると、振舞いの適合性が問題になる。**Allen と Garlan の Wright**（[AG97, §§8.1–8.2, 定義8.1.2・定理8.2.3](https://ix.cs.uoregon.edu/~michal/Classes/f01/fsv/papers/Allen-Garlan.pdf)）は、component の port と connector の role・glue を CSP によって記述し、保守的かつ deadlock-free な connector へ適合する port を接続したときの deadlock-free 性を示す。

**AAT の寄与：** 型付き Atom 語彙と正の論理の Law（[第I部](../ch01-atoms-laws-theories/)）から出発し、係数環上の実現（[第II部](../ch04-coefficient-realizations/)）を構成する。[第5章](../ch05-quantities-and-law-geometry/)では、入力と定義可能性が固定構造から決まる等式 Law について、残差イデアルの消滅によって充足条件を表す。これにより、意味保存変更の空間（[第III部](../ch07-semantic-changes-and-composition/)）、固定部分と許可範囲に相対的な修復（[第11章](../ch11-ariadne-relative-repairs/)）、reading と係数に沿う輸送（[第14章](../ch14-transport-along-readings/)）、構成経路の比較（[第15章](../ch15-generated-comparisons/)）を同一の幾何の上で扱う。

## 2. 局所整合性とコホモロジー的障害

部分ごとに与えた振舞いを一つのシステムの振舞いとして読む構成には、**Goguen の層の意味論**（[Goguen92, §§2・3.1–3.3, 命題26](https://ncatlab.org/nlab/files/Goguen-SheafSemantics.pdf)）がある。オブジェクトを層、相互作用を図式として扱い、完備性の下でシステムの振舞いを図式の極限として得る。設計 view を前層として共通パラメータ上で貼り合わせる研究も、二つずつの交わりでの一致による層条件を用いる（[Gibson26, 定義3.2・定理4.1](https://arxiv.org/html/2605.08609v1)）。

大域的な延長の存在を問う構図は **contextuality** の研究にも現れる。**Abramsky と Brandenburger**（[AB11, §§2.2–2.5, 定理8.1](https://arxiv.org/pdf/1102.0264v7)）は測定 context ごとの分布の大域延長と factorizable な hidden-variable model の存在を対応づけ、**Abramsky・Mansfield・Barbosa**（[AMB12, §4, 命題4.2–4.3・§5](https://arxiv.org/pdf/1111.3620v2)）は support を自由可換群で線形化して Čech 障害類を構成した。非零の障害は延長不能性を示す一方、障害が零でも線形化前の延長には追加条件が要る（Hardy model）。

**AAT の寄与：** torsor の切断による自明化という標準事実（[Stacks, Tag 03AG](https://stacks.math.columbia.edu/tag/03AG)）を Law の評価と相対修復空間（**アリアドネ**、[第11章](../ch11-ariadne-relative-repairs/)）に結びつけ、文脈と係数の二方向 descent（[第10章](../ch10-descent-of-realizations-and-changes/)）、変形・交差・混合・整数の各障害（[第12章](../ch12-deformations-and-obstructions/)、[付録C](../appendix-c-homological-constructions/)）を展開する。先行研究 **SAGA**（[SAGA, §§3.4–3.7・4–5, 定理5.1–5.2](https://arxiv.org/html/2608.21458v1)）の比較を基礎に、reading の変更や被覆の細分に沿う診断族と指定障害類の比較（[第16章](../ch16-diagnostic-families/)、[付録D](../appendix-d-finite-roots-and-stalks/)）へ拡張している。

## 3. 抽象化と情報の保存

読取りに残すべき情報は答えたい問いに応じて変わる。**Cousot と Cousot の抽象解釈**（[CC77, §§5–7, pp. 240–243](https://www.di.ens.fr/~cousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf)）は具体領域と抽象領域を順序構造で結び、局所的な近似から大域的不動点計算の健全性を導く。**Giacobazzi ら**（[GRS00, §3, p. 372](https://www.sci.unich.it/~scozzari/paper/JACM00.pdf)）は抽象化と意味操作の可換性（completeness）を不動点結果の completeness と区別した。

**AAT の寄与：** [第VI部（第17–21章）](../ch17-occurrence-identity/)において、欠測・開領域のもとで何が確定し次に何を読むべきか（[第18章](../ch18-partial-presentations/)）、観測改訂時の無効化錐と包含極小な由来支持（[第19章](../ch19-observation-revision/)）、観測の核条件による十分性と局所可視性・最小公開補完（[第20章](../ch20-observation-sufficiency/)）、さらに必要情報の構成可能な層別化・凍結範囲の三項保存則・整数修復の核条件・許可範囲と観測費用の同時最適化（[第21章](../ch21-repair-and-observation/)）を精密に特徴づける。

## 4. 輸送と基底変換

schema を変えればデータもそれに沿って移す必要がある。**Spivak の functorial data migration**（[Spivak12, §§3.2・3.4–3.5・4, 命題4.2.1・4.3.1](https://arxiv.org/pdf/1009.1166v3)）は schema の関手に沿う制限 $\Delta$ とその左右随伴 $\Sigma, \Pi$ による三つの移送関手を構成する。**Schultz らの algebraic database**（[SSVW17, §§6–9](https://arxiv.org/pdf/1602.03501v3)）は型・演算・方程式を proarrow equipment の二重圏へ統合した。合成経路の比較における mate と Beck–Chevalley 条件は **Shulman の framed bicategory**（[Shulman08, §13, 定義13.11](https://tac.mta.ca/tac/volumes/20/18/20-18.pdf)）および fibred category の標準理論（[Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)）に基礎をもつ。

**AAT の寄与：** [第14章](../ch14-transport-along-readings/)で、理論解釈・reading・係数環の射の三方向に沿う輸送を複製・テンソル・有限局所自由多項式の各実現方式で統一的に構成し、部分操作の定義域交差に生じる $\mathrm{Tor}$ 障害を明示的に扱う。[第15章](../ch15-generated-comparisons/)では随伴から比較射を構成し、その可逆性を調べる。さらに、同型な比較射に冪等射による正規化を施すと、Karoubi 圏で対応する像の間に同型が得られることを示す。

## 5. lens・更新と比較を保つ変更

view の更新では読取りに現れない情報の扱いが要となる。**Bancilhon と Spyratos**（[BS81, §§3・5・7, 定理5.6・7.1](https://www.inf.unibz.it/franconispace/lib/exe/fetch.php?media=organisation%3Asakt%3A2013%3A5.pdf)）は非可視情報を complement として固定し、一意な translation を定めた。**Foster らの lens**（[FGMPS04, §3.1, 定義3.1.2–3.1.3](https://www.cis.upenn.edu/~bcpierce/papers/newlenses-full.pdf)）は `get`/`put` 法則による双方向変換を公理化し、**Johnson・Rosebrugh・Wood**（[JRW12, §§3–4, 命題3.1–3.2・4.3](https://mta.ca/~rrosebru/articles/Lens2Cambridge.pdf)）はこれを complement と split opfibration に関係づけた。

**AAT の寄与：** 全域 lens と状態付きプロトコルを意味の対象の具体例として位置づけ、持ち上げ可能な可視変更の群への射影が定める群拡大を調べる。個々の変更の持ち上げを分類し、合成を保つ持ち上げの選択にどのような障害があるかを示す（[第9章](../ch09-quotients-symmetry-and-lifts/)）。操作による状態の結びつきが隠れた状態の変更自由度をどう決めるかを統一的に導く。

## 6. 表示・局所再構成・有限決定

演算と方程式からモデルの圏を得る基礎には **Lawvere の関手的意味論**（[Lawvere63, pp. 869–870](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/lawvere.pdf)）と **Barr–Wells の sketch**（[BW85, 第4章 §1.2](https://tac.mta.ca/tac/reprints/articles/12/tr12.pdf)）がある。**Berger らの nerve theorem**（[BMW12, 定理1.10](https://math.univ-cotedazur.fr/~cberger/arities.pdf)）は arity を持つ monad の nerve の充満忠実性を与え、**Kelly の Cauchy completion**（[Kelly82, §5.8, 定理5.36](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kelly-book.pdf)）は冪等射の分裂を統制する。なお『Algebraic Databases』2025 年第 3 版（[SSVW17, Appendix B.1–B.3](https://arxiv.org/pdf/1602.03501v3)）が指摘する通り、構文上の表示射と意味上の射の区別は本質的である。

**AAT の寄与：** [第VII部（第22–24章）](../ch22-reconstruction-from-local-models/)では、原始的な局所条件から充満忠実性と本質的全射性を直接示して実現の圏と局所モデルの圏の同値を得（[Stacks, Tag 02C3](https://stacks.math.columbia.edu/tag/02C3)）、有限ハンケル表からの最小線形実現の復元（[第23章](../ch23-finite-determination/)）、全域多項式操作の一様語長有限性（[第24章](../ch24-uniform-finiteness/)）、および有限移行幅と時間付き局所費用合成による最適経路の再構成（[付録E](../appendix-e-change-paths-and-costs/)）へ至る。

## まとめ：Rising Sea としての位置づけ

AAT の寄与は、実現・意味保存変更・相対修復・コホモロジーおよび整数障害・観測十分性・有限再構成を一つの相対幾何の基礎（**Rising Sea**）の上で統一的に構成し、各構成を結ぶ定理群を与えた点にある。
