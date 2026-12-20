---
layout: research.njk
lang: ja
navSection: aat
monographLayout: true
katex: true
title: "代数的アーキテクチャ論（AAT）— SHIGURE モノグラフ"
heading: "代数的アーキテクチャ論（AAT）"
eyebrow: "AAT // SHIGURE 版 · 日本語"
abstract: "Atom と Law から意味の対象と射を定め、実現の幾何・意味保存変更・相対修復（アリアドネ）・観測と必要情報・再構成と有限決定を体系的に展開する全7部24章＋付録A–Eのモノグラフ。"
description: "代数的アーキテクチャ論（SHIGURE）全7部24章＋付録A–Eの日本語モノグラフ公開版。問いから定理への対応表および全7部案内。"
order: 150
llmsLabel: "SHIGURE Monograph Overview (JA)"
sourcePath: "docs/aat/algebraic_geometric_theory/README.md"
---

Algebraic Architecture Theory（AAT）は、Atom と Law によって意味の対象と射を定め、その実現・変更・修復の全体を調べる純粋数学の理論である。まず共通の語彙によって何を区別するかを指定し、実際の状態・操作・関係・量をもつモデルを構成する。そのうえで、モデルの族が定める幾何、局所データからの組み立て、修復や変形の障害、そして判断と再構成に必要な情報を体系的に扱う。

本書の中心となる問いは次の二つである。

> Law・操作・観測を指定すると、どのような実現と変更が可能になるか。
> その全体の幾何から、修復の存在と自由度、および判断と構成に必要な情報をどのように導けるか。

## 入口と付録・監査索引

- [序論](introduction/)：AAT の全体像、基本概念と台帳の例、四つの問いと七部構成の案内。
- [共通記号](notation/)：対象、写像、係数、文脈に用いる記号の一覧と使い分け。
- [付録A 正の論理の導出と健全性](appendix-a-positive-logic/)：理論解釈に用いる正の論理の導出規則と健全性。
- [付録B 係数・アフィン構成・descent](appendix-b-coefficients-and-descent/)：第II部で用いる係数変更、アフィン構成、および局所からの組み立て。
- [付録C 関係・分解・逆極限・整数障害](appendix-c-homological-constructions/)：余接複体、正則列と形式的滑らかさ、導来逆極限、$\mathrm{Tor}$ と交差、整数修復の有限算術判定、調和レギュレータ、Fitting イデアルと単純根。
- [付録D 有限根スキーム・診断次元・降下](appendix-d-finite-roots-and-stalks/)：診断次元の原始実現、幾何点の茎、スペクトル根診断の降下と選択。
- [付録E 変更経路・移行幅・費用](appendix-e-change-paths-and-costs/)：移行の一時資源、有限グラフの最適語、時間を含む局所費用合成と全比較の再構成。
- [関連研究と新規性](related-work/)：institution、層の意味論、contextuality、抽象解釈、関手的データ移送、lens、sketch 等との位置づけと比較。
- [Lean 4 証明状況](status/) および [Formal Anchors 監査索引](formal-anchors/)：各部の形式化の範囲、代表的な Lean 宣言と公理監査。

## 全7部24章の構成

全7部24章の論証は、原始的な宣言から意味を保つ変更の全体を構成し、修復と障害、観測と必要情報、再構成と有限決定へと進む。全体の見通しとなる四つの到達点と、それらを支える四つの接続は、[序論](introduction/)からたどることができる。

### 第I部 Lawと意味の基礎（第1–3章、付録A）

証明はこの部と付録Aの中で閉じる。Atom 語彙、署名、Law、モデルと射、および宣言の文脈による制限と局所モデルを定める。

1. [第1章 Atom・Law・理論の指定](ch01-atoms-laws-theories/)
2. [第2章 意味の対象と射](ch02-models-and-morphisms/)
3. [第3章 文脈と局所モデル](ch03-contexts-and-local-models/)

### 第II部 実現の族とLawの幾何（第4–6章、付録B）

第I部の結果を用い、係数環上の実現の表示、量と Law が定める相対幾何、モデルの族のモジュライ、および係数の descent を構成する。

4. [第4章 係数的実現と意味の回復](ch04-coefficient-realizations/)
5. [第5章 量とLawから生じる相対幾何](ch05-quantities-and-law-geometry/)
6. [第6章 構造の族と実現のモジュライ](ch06-families-and-moduli/)

### 第III部 意味を保つ変更の全体（第7–9章）

意味を保つ変更の全体と条件付きの変更族を構成し、さらに商、対称性、代表の選択、持ち上げの分類を行う。

7. [第7章 意味保存変更と合成の幾何](ch07-semantic-changes-and-composition/)
8. [第8章 条件を満たす変更と図式補完](ch08-constrained-changes-and-completions/)
9. [第9章 商・対称性・持ち上げの分類](ch09-quotients-symmetry-and-lifts/)

### 第IV部 局所変更・修復・障害（第10–13章、付録C）

文脈と係数の 2 方向の descent、固定部分と許可範囲に相対的な修復の全体（**アリアドネ**）、変形と交差の障害、および有限断片からの大域的な復元を構成する。

10. [第10章 実現と変更のdescent](ch10-descent-of-realizations-and-changes/)
11. [第11章 固定部分と変更範囲に相対的な修復の全体――アリアドネ](ch11-ariadne-relative-repairs/)
12. [第12章 変形・特異性・修復の障害](ch12-deformations-and-obstructions/)
13. [第13章 有限部分から大域へ](ch13-fragments-and-globalization/)

### 第V部 輸送・比較・診断（第14–16章、付録D）

reading と係数に沿う輸送、生成される比較と正規化、および診断の族と指定された障害の比較を構成する。

14. [第14章 reading と係数に沿う輸送](ch14-transport-along-readings/)
15. [第15章 生成比較と正規化](ch15-generated-comparisons/)
16. [第16章 診断の族と障害の比較](ch16-diagnostic-families/)

### 第VI部 観測と必要情報（第17–21章）

原始出現の同定と観測語彙から、部分提示の補完・確定評価、観測の改訂・多源統合へ進む。構造制約から同定と無効化範囲を構成し、必要な補助属性・未観測スロット・検証項目を求める。完成した候補族については、判定・数値補正・解の選択に十分な情報、局所公開の補完、整数の自由・剰余障害、上書き置換と修復範囲・観測費用を調べる。

17. [第17章 出現の同定と観測語彙](ch17-occurrence-identity/)
18. [第18章 部分提示・欠測と開領域の確定評価](ch18-partial-presentations/)
19. [第19章 観測の改訂・無効化範囲と多源統合](ch19-observation-revision/)
20. [第20章 観測の十分性と選択](ch20-observation-sufficiency/)
21. [第21章 修復と観測](ch21-repair-and-observation/)

### 第VII部 再構成と有限決定（第22–24章、付録E）

原始的な局所表から対象・すべての射・条件付き変更と修復の全体を再構成する。有限決定と実効的復元、最小線形実現の有限ハンケル表からの復元、および全域多項式操作の全語判定に十分な一様語長を構成する。付録Eでは有限移行と最適経路の復元へ展開する。

22. [第22章 局所モデルからの再構成](ch22-reconstruction-from-local-models/)
23. [第23章 有限決定と最小実現の復元](ch23-finite-determination/)
24. [第24章 全域多項式操作の一様有限性](ch24-uniform-finiteness/)

## 問いから定理へ

| 問い | 主な構成と証明 |
| --- | --- |
| 同じ名前の出現をどこまで同一視し、何を属性として分離すべきか | [最小機能閉包](ch17-occurrence-identity/#171-原始出現と機能的な同一視)、[使用文脈](ch17-occurrence-identity/#172-使用文脈と健全な商)、[補助属性の最小値域](ch17-occurrence-identity/#173-補助属性の最小値域) |
| 欠測や開いた担体から、何が確定し次に何を読むべきか | [補完と超評価](ch18-partial-presentations/#182-超評価と三値評価)、[解の一意性と必要スロット](ch18-partial-presentations/#183-解の量化と必要なスロット)、[局所網羅](ch18-partial-presentations/#184-担体の開領域と局所網羅) |
| 観測の訂正後に何を保ち、複数の記録のどこを検証すべきか | [無効化錐と射影の不変性](ch19-observation-revision/#192-構造制約から作る無効化錐)、[多源衝突](ch19-observation-revision/#194-多源提示と高次の構造衝突)、[最小由来支持](ch19-observation-revision/#195-検証後に結論を支える最小項目) |
| 指定した補正や修復全体を比較先から戻せるか | [指定補正・全解・残差](ch16-diagnostic-families/#167-指定した補正をそのまま持ち上げる)、[原始比較と修復のファイバー](ch11-ariadne-relative-repairs/#1110-原始操作の比較と指定修復のファイバー) |
| 診断は表示変更や局所貼り合わせでどう変わるか | [支持付き細分](ch16-diagnostic-families/#168-支持と整合する表示変更)、[実セル交差](ch16-diagnostic-families/#169-実セル交差による二領域の貼り合わせ)、[安全性と有限観測幅](ch20-observation-sufficiency/#206-全-law-族に対する安全性と有限幅観測) |
| 修復に必要な情報は構造と範囲によってどう変わるか | [構成可能な層別化](ch21-repair-and-observation/#216-構造パラメータと必要情報の層別化)、[凍結範囲の保存則](ch21-repair-and-observation/#219-凍結範囲と必要情報の三項保存則) |
| 未定義状態・係数変更・Law の変更は何を変えるか | [単項部分操作の商](ch09-quotients-symmetry-and-lifts/#96-単項部分操作の商と保存切断)、[線形定義域と $\mathrm{Tor}$](ch14-transport-along-readings/#146-線形定義域の交差と値写像)、[Law 生成余法係数](ch12-deformations-and-obstructions/#127-lawが生成する余法係数と指定切断の一次持ち上げ) |
| 有限の公開語から実現とモジュライを構成できるか | [有限ハンケル表](ch23-finite-determination/#234-有限ハンケル表からの最小実現)、[内在的生成元と Grassmann 表示](ch06-families-and-moduli/#66-入力語による内在的生成元と最小実現) |
| 整数障害や実現族上の診断をどう読むか | [整数障害と指定比較](ch16-diagnostic-families/#1612-整数障害有限素数冪指定比較)、[診断次元の実現](ch16-diagnostic-families/#1611-診断次元を実現する幾何)、[根診断の降下と選択](ch16-diagnostic-families/#1613-固有値の根診断と商上の選択) |
| 複数の変更や次の要求を同時に実現できるか | [混合・三重障害](ch12-deformations-and-obstructions/#128-二変更の混合障害と三重持ち上げ)、[要求の持ち上げ](ch12-deformations-and-obstructions/#1210-指定要求の持ち上げと滑らかな開集合) |
| 部分観測だけで不能性や外部への置換を保証できるか | [閉部分表示と共有宣言](ch11-ariadne-relative-repairs/#1112-部分観測の不能証拠と任意の外部への置換)、[重み付き問い合わせ](ch21-repair-and-observation/#2110-有限候補の重み付き観測) |
| 許容変更を局所的に評価し、共有値から解を貼り合わせるには何を公開すべきか | [局所可視性の核条件](ch20-observation-sufficiency/#209-許容変更全体での局所可視性)、[共有照合と最小公開補完](ch20-observation-sufficiency/#2010-公開された共有値と解の貼り合わせ) |
| 整数修復と上書き置換に必要な観測はどう違うか | [整数修復の二つの核条件](ch21-repair-and-observation/#2111-整数アフィン修復の観測十分性)、[上書き後の実効入力行列](ch21-repair-and-observation/#2113-平行移動補正と具体的な上書き置換)、[範囲と観測のパレート最適化](ch21-repair-and-observation/#2114-許可範囲と観測費用の同時最適化) |
| 全域多項式操作のすべての語を有限に判定できるか | [一様語長と安全スキーム](ch24-uniform-finiteness/#244-最大安全状態スキームと係数変更)、[普遍係数の停止算法](ch24-uniform-finiteness/#243-普遍係数と計算可能な一様語長) |
| どの幅と資源で移行でき、最適経路をどう戻せるか | [移行幅と接続資源](appendix-e-change-paths-and-costs/#e2-law同時変更数一時資源)、[最適経路 groupoid](appendix-e-change-paths-and-costs/#e4-時間を含む局所合成と全最小解) |

## 数学の基礎と参照先

モノグラフでは[共通記号](notation/)で基礎となる規約を定め、各結果に必要な仮定を明示する。理論と ArchSig および実証評価を結ぶ公開論文は [arXiv:2612.22869](https://arxiv.org/abs/2612.22869) と [Zenodo 再現パッケージ](https://zenodo.org/records/25205222) を参照できる。先行研究との比較、Lean 4 での形式化の範囲、対応する宣言は、それぞれ[関連研究と新規性](related-work/)、[Lean 4 証明状況](status/)、[Formal Anchors 監査索引](formal-anchors/) にまとめている。
