---
layout: research.njk
lang: ja
navSection: aat
monographLayout: true
katex: true
title: "付録A 正の論理の導出と健全性 — AAT モノグラフ"
heading: "付録A 正の論理の導出と健全性"
eyebrow: "付録 A"
abstract: "第1章で導入した Law の導出と理論解釈の合成に用いる正の論理の証明体系を定め、健全性と翻訳に関する基本性質を証明する。"
description: "AAT 付録A：正の論理の証明体系、健全性定理、理論解釈による翻訳と導出の保存。"
order: 166
llmsLabel: "AAT 付録A: 正の論理の導出と健全性 (JA)"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_a_positive_logic.md"
---

この付録では、[第1章](../ch01-atoms-laws-theories/)で導入した Law の導出および理論解釈の合成に用いる正の論理の証明体系を定め、その健全性と翻訳に関する基本性質を証明する。構文は、変数の等式、関係・定義域・グラフを変数に適用した原子式、および論理記号 $\top,\bot,\wedge,\vee,\exists$ からなる。各式と各導出木はいずれも有限とするが、理論に属する Law の族全体は任意の小さい集合であってよい。

## A.1 導出規則

式は束縛変数の $\alpha$-同値を除いて扱う。以下のすべての置換は捕獲を避けて行い、特に規則6の $\varphi[y/x]$ では、$\varphi$ 内の束縛変数を $y$ と衝突しないように改名する。

シークエント（sequent） $\varphi\vdash_\Gamma\psi$ は、型付き変数文脈 $\Gamma$ の任意の割当てにおいて、$\varphi$ の成立が $\psi$ の成立を含意することを表す。次の 7 種類の規則から有限回で構成される導出が存在するとき、それを $\mathbb T\vdash(\varphi\vdash_\Gamma\psi)$ と書く。

1. **前提と切断.** 反射律 $\varphi\vdash\varphi$ を許す。また、$\varphi\vdash\psi$ と $\psi\vdash\theta$ から $\varphi\vdash\theta$ を導く（切断）。さらに、理論 $\mathbb T$ の必須 Law と、署名のグラフの構造公理（式(1.1)）を前提として用いることを許す。
2. **変数.** 文脈 $\Gamma$ のすべての変数から別の文脈 $\Delta$ の変数への型を保つ写像に沿う変数置換を許す。この写像は、式に自由出現しない $\Gamma$ の変数についても指定する。また、文脈への未使用変数の追加を許す。いずれの場合も、束縛変数は自由変数の捕獲を避けるようあらかじめ改名する。
3. **真偽.** $\varphi\vdash\top$ および $\bot\vdash\varphi$ を許す。
4. **連言.** 射影 $\varphi\wedge\psi\vdash\varphi$、$\varphi\wedge\psi\vdash\psi$ を許す。また、$\theta\vdash\varphi$ と $\theta\vdash\psi$ から $\theta\vdash\varphi\wedge\psi$ を導く。
5. **選言.** 入射 $\varphi\vdash\varphi\vee\psi$、$\psi\vdash\varphi\vee\psi$ を許す。また、$\theta\wedge\varphi\vdash\chi$ と $\theta\wedge\psi\vdash\chi$ から $\theta\wedge(\varphi\vee\psi)\vdash\chi$ を導く。
6. **存在.** 変数 $y$ が $\Gamma$ 内の正しい型の変数であるとき、存在導入 $\varphi[y/x]\vdash_\Gamma\exists x\,\varphi$ を許す。また、$x$ が $\theta,\chi,\Gamma$ に自由出現しないとき、$\theta\wedge\varphi\vdash_{\Gamma,x}\chi$ から存在除去 $\theta\wedge\exists x\,\varphi\vdash_\Gamma\chi$ を導く。
7. **等号.** 反射律 $\top\vdash_x x=x$ を許す。また、同じ sort の変数 $x,y$ について、捕獲を避けた置換により $x=y\wedge\varphi(x,\boldsymbol z)\vdash\varphi(y,\boldsymbol z)$ を許す。

有限個の連言と選言は、二項の規則と真偽定数 $\top,\bot$ を組み合わせて扱う。
以下で使う一般項の値グラフの一価性は、A.3節の命題A.2の証明第1段で、上の基本規則とグラフの構造公理だけから導出する。その帰納的導出は部分項の代入規則にも導出の翻訳にも依存しないため、先に用いてよい。

部分項の代入 $\theta=(\theta_i)$ については、第1章の定義1.7と同様に、すべての代入項 $\theta_i$ の定義可能性 $\mathrm{Def}_\theta$ を Law の入力条件へ加える。導出の上では、新しい変数 $x_i$ と値グラフの連言 $\bigwedge_iE_{\theta_i}(\boldsymbol d,x_i)$ を用い、元のシークエントへ変数置換を施した後、その値を存在量化して扱う。グラフの一価性と式の構文帰納法により、$\exists\boldsymbol x\,(\bigwedge_iE_{\theta_i}\wedge\varphi(\boldsymbol x))$ は $\mathrm{Def}_\theta\wedge\varphi[\theta]$ と相互に導出できる。実際、原子式では一価性により同じ値を等号置換し、連言では一価性によって 2 組の証人を一致させ、選言では成立する枝へ、存在量化では変数の捕獲を避けて証人を移せばよい。したがって、$\varphi\vdash_\Gamma\psi$ の導出から $\mathrm{Def}_\theta\wedge\varphi[\theta]\vdash_\Delta\psi[\theta]$ の導出が得られる。なお、すべての $\theta_i$ について全域性が導出できる場合には、$\mathrm{Def}_\theta$ を導出してこの前提を落とすことができる。

また、空の担体を許すため、未使用の変数を文脈から取り除く操作は無条件の規則にはしない。

## A.2 健全性

まず、A.1節の導出規則がモデルにおける意味的な充足に関して健全であることを確かめる。

**命題A.1（導出の健全性）.**
構造 $A$ が理論 $\mathbb T$ のすべての必須 Law を満たし、かつ $\mathbb T\vdash(\varphi\vdash_\Gamma\psi)$ であるならば、任意の割当て $\gamma\in X_\Gamma(A)$ について、$A\models\varphi(\gamma)$ から $A\models\psi(\gamma)$ が従う。

**証明.**
導出木の高さに関する帰納法で示す。

- **基礎段階**：理論の必須 Law は $A$ がモデルであるという仮定そのものから成り立ち、グラフの構造公理（式(1.1)）は全域写像と部分写像の定義から成り立つ。
- **前提・切断・変数・真偽・連言・選言**：前提と切断は含意の反射性と推移性である。変数置換の規則では変数写像に沿って割当てを対応する成分へ引き戻し、文脈への未使用変数の追加では与えられた割当ての制限を用いる。真偽と連言の規則はそれぞれの充足の定義から直ちに従う。選言除去では、与えられた割当てで成立している方の枝に帰納法の仮定を適用する。
- **存在量化**：存在導入では、割当ての $y$ 成分をそのまま証人とする。存在除去では、前提の存在量化 $\exists x\,\varphi$ の証人 $a\in X_s(A)$ を $x$ へ割り当てて帰納法の仮定を適用し、$\chi$ の成立を得る。$x$ は $\theta,\chi$ に自由出現しないため、得られた $\chi$ の成立は元の文脈 $\Gamma$ 上の主張である。
- **等号**：等号の反射律は明らかである。等号置換では、同じ値を割り当てた二つの変数の交換が式の充足を変えないことを用いる。これは、原子式の集合としての解釈から始めて論理演算と存在量化について構文帰納法を行えば得られる。

以上ですべての最終規則を尽くしたため、命題が証明された。□

## A.3 翻訳と導出

本節では、定義1.9の理論解釈に関して三つの結果を順に証明する。まず導出が翻訳に沿って保存されること（命題A.2）を示し、次に項と式の翻訳が合成・恒等・解釈の同値関係と相互導出の範囲で整合すること（補題A.3）を確かめ、最後にこれらを用いて理論と解釈が圏 $\mathbf{Th}$ をなすこと（命題A.4）を証明する。

**命題A.2（導出の翻訳）.**
定義1.9の理論解釈 $u:\mathbb T\to\mathbb T'$ について、$\mathbb T$ で導出可能な任意のシークエントの翻訳は、$\mathbb T'$ で導出できる。

**証明.**
**1. 任意の項の値グラフの一価性.**
まず任意の項 $t$ について、$E_t(\boldsymbol x,y)\wedge E_t(\boldsymbol x,z)\vdash y=z$ が導出できることを、$t$ の構文木に関する帰納法で示す。
変数の場合は等号規則から直ちに得られる。操作適用の場合は、式(1.3)の展開から 2 組の存在の証人を取り出し、各引数に対する帰納法の仮定によってそれらを等しくする。等号置換を施した後、原始グラフの一価性（式(1.1)）を適用し、最後に存在除去を行えばよい。この議論は全域操作でも部分操作でもまったく同じである。束縛式 $\mathrm{let}\,z=t_1\mathrm{\,in\,}t_2$ では、先に評価される項 $t_1$ の一価性によって束縛変数の値を等しくし、本体 $t_2$ の一価性を適用する。

**2. グラフの構造公理の翻訳の導出.**
全域操作（および量）のグラフ $G_f$ を $E_{\tau_f}$ へ翻訳したとき、その一価性は直前に示した一般の項の一価性であり、全域性は解釈 $u$ が保持している導出 $\top\vdash\mathrm{Def}_{\tau_f}$ そのものである。部分操作 $p$ の一価性も同様であり、グラフから定義域への含意と定義域上での値の存在は、解釈が保持する導出 $\delta_p\dashv\vdash\exists y\,E_{\tau_p}$ から得られる。以上により、すべてのグラフの構造公理の翻訳が $\mathbb T'$ で導出された。

**3. 導出木に関する帰納法.**
$\mathbb T$ における任意の導出を、その導出木に関する帰納法で $\mathbb T'$ の導出へ移す。必須 Law の適用は解釈 $u$ に付随する翻訳 Law の導出で置き換え、グラフの構造公理の適用は第2段の導出で置き換える。切断・真偽・連言・選言・存在の規則は、翻訳後の式に対して同じ推論規則を適用する。変数の sort は $u$ で送り、束縛変数は新鮮さを保つように改名する。等号置換は、原子関係の翻訳が複合的な正の式になったとしても、式全体に対する同じ等号置換規則としてそのまま適用できる。以上で導出の翻訳が得られた。□

**補題A.3（項と式の翻訳の比較）.**
理論解釈 $u:\mathbb T\to\mathbb T'$ および $v:\mathbb T'\to\mathbb T''$ について、次の相互導出がそれぞれ対応する翻訳先の理論で成り立つ。

```math
\begin{aligned}
E_{u(t)}&\dashv\vdash u(E_t),&
\mathrm{Def}_{u(t)}&\dashv\vdash u(\mathrm{Def}_t),\\
(v\circ u)(\varphi)&\dashv\vdash v(u(\varphi)),&
\mathrm{id}(\varphi)&\dashv\vdash\varphi.
\end{aligned}
```

ここで $v\circ u$ の翻訳データは定義1.9で構成した合成候補である。また、二つの解釈 $u,u':\mathbb T\to\mathbb T'$ が定義1.9の等号の条件を満たすならば、任意の正の式 $\varphi$ について $u(\varphi)\dashv\vdash u'(\varphi)$ であり、任意の項 $t$ について $E_{u(t)}\dashv\vdash E_{u'(t)}$ である。

**証明.**
**1. 値グラフと定義可能性の翻訳比較.**
最初の主張 $E_{u(t)}\dashv\vdash u(E_t)$ を項 $t$ の構文木に関する帰納法で示す。変数の場合は同じ sort の等号となるため自明である。
操作適用 $e(t_1,\ldots,t_m)$ の翻訳 $u(e(\boldsymbol t))$ は、定義1.9により、すべての $u(t_i)$ を先に評価してから $\tau_e$ を評価する入れ子の束縛式である。その値グラフは

```math
\exists\boldsymbol z\,
\left(\bigwedge_iE_{u(t_i)}(\boldsymbol x,z_i)
 \wedge E_{\tau_e}(\boldsymbol z,y)\right)
```

と相互に導出できる。実際、入れ子の存在量化から証人を順に取り出し、同じ証人を用いて逆向きに存在導入すればよい。ここで各引数に対する帰納法の仮定と $u(G_e)=E_{\tau_e}$ を用いると、上の式は $u(E_{e(\boldsymbol t)})$ と相互に導出できる（空の引数列に対しても同じ議論が成り立つ）。
既存の束縛式については、束縛変数を捕獲しないように改名して帰納法の仮定を用いることで、

```math
\begin{aligned}
E_{u(\mathrm{let}\ z=a\ \mathrm{in}\ b)}
 &=\exists z\,(E_{u(a)}\wedge E_{u(b)})\\
 &\dashv\vdash\exists z\,(u(E_a)\wedge u(E_b))\\
 &=u(E_{\mathrm{let}\ z=a\ \mathrm{in}\ b})
\end{aligned}
```

を得る。両辺の出力変数を存在量化すれば、定義可能性の相互導出 $\mathrm{Def}_{u(t)}\dashv\vdash u(\mathrm{Def}_t)$ も直ちに従う。

**2. 式の合成比較・恒等比較の原子式の場合.**
合成比較 $(v\circ u)(\varphi)\dashv\vdash v(u(\varphi))$ を原子式について確認する。変数の等号は両側とも同じ等号へ、関係 $r$ と定義域 $D_p$ は定義によりそれぞれ $v(u(r))$ と $v(u(D_p))$ へ送られる。グラフの原子式 $G_e$ については、合成候補の翻訳 $E_{v(\tau_e^u)}$ と逐次翻訳 $v(E_{\tau_e^u})$ が、第1段のグラフ比較を $v$ と項 $\tau_e^u$ に適用することで相互に導出できる。

恒等比較 $\mathrm{id}(\varphi)\dashv\vdash\varphi$ については、グラフの原子式 $G_e(\boldsymbol x,y)$ の翻訳は $E_{e(\boldsymbol x)}(\boldsymbol x,y)$ となるが、式(1.3)の展開に現れる等号の証人を等号置換して存在除去することで $G_e(\boldsymbol x,y)$ と相互に導出できる。その他の原子式は恒等翻訳によって変わらない。

**3. 論理構文子に関する合同性.**
相互導出はすべての正の論理構文子に関して合同的である。すなわち、連言では各成分の導出を合わせ、選言では各枝で導出して選言除去を用い、存在量化では証人を取り出してその拡張文脈で導出してから同じ証人を存在導入すればよく、$\top,\bot$ はそのままである。この合同性を式の構文木に沿って繰り返すことで、第2段の原子式の結果から合成比較と恒等比較がすべての正の式へ延長される。

**4. 解釈の等号との整合.**
$u,u'$ が定義1.9の等号の条件を満たすとは、sort 写像が等しく、かつ各グラフ・関係・定義域の原子式の翻訳が相互に導出可能であることである。したがって、第3段と同じ合同性の帰納法により、すべての正の式 $\varphi$ について $u(\varphi)\dashv\vdash u'(\varphi)$ を得る。これを $\varphi=E_t$ に適用し、両側に第1段のグラフ比較 $E_{u(t)}\dashv\vdash u(E_t)$ および $E_{u'(t)}\dashv\vdash u'(E_t)$ を合わせれば、$E_{u(t)}\dashv\vdash E_{u'(t)}$ が従う。□

以上の準備により、理論とその解釈が圏をなすことを証明できる。

**命題A.4（理論の圏）.**
定義1.9の合成候補は理論解釈の条件を満たし、解釈の等号は左右からの合成によって保たれる。同値な解釈を同一視すると、恒等解釈と合成は単位律と結合律を満たし、理論の圏 $\mathbf{Th}$ が定まる。

**証明.**
**1. 合成候補と恒等候補が解釈であること.**
合成候補 $v\circ u$ の全域操作（または量）の項は $v(\tau_f^u)$ である。$u$ のもつ全域性の導出 $\top\vdash\mathrm{Def}_{\tau_f^u}$ を命題A.2によって $v$ で翻訳すると $\top\vdash v(\mathrm{Def}_{\tau_f^u})$ を得て、さらに補題A.3によって右辺を $\mathrm{Def}_{v(\tau_f^u)}$ へ移せるため、合成項は全域性を満たす。部分操作 $p$ についても、$u$ の導出 $\delta_p^u\dashv\vdash\mathrm{Def}_{\tau_p^u}$ を命題A.2で翻訳し、補題A.3を適用することで $v(\delta_p^u)\dashv\vdash\mathrm{Def}_{v(\tau_p^u)}$ を得る。また、各必須 Law の $u$ による翻訳導出を命題A.2で $v$ に沿って翻訳すると $v(u(\iota_\ell))\vdash v(u(\chi_\ell))$ が得られ、補題A.3の式の合成比較と切断規則により $(v\circ u)(\iota_\ell)\vdash(v\circ u)(\chi_\ell)$ を得る。よって合成候補は解釈のすべての条件を満たす。恒等候補が解釈であることは、元の必須 Law とグラフの構造公理から直ちに従う。

**2. 同値関係と代表からの独立性.**
解釈の等号の反射性・対称性・推移性は、相互導出のそれぞれの性質から従う。合成 $v\circ u$ において内側の代表を $u$ から同値な $u'$ へ取り替えるときは、$u,u'$ の原子式の相互導出を命題A.2で $v$ に沿って翻訳し、補題A.3によって合成の値グラフへ移せばよい。外側の代表を $v$ から同値な $v'$ へ取り替えるときは、補題A.3の最後の主張を $u$ の関係式・定義域式・操作項のグラフに適用すればよい。したがって合成の同値類は両側の代表の選び方によらない。

**3. 単位律.**
恒等解釈との合成について、関係式と定義域式には補題A.3の恒等比較をそのまま用いる。操作グラフについては、左から恒等を合成した場合は補題A.3のグラフ比較と恒等比較により
$E_{\mathrm{id}(\tau_e^u)}\dashv\vdash\mathrm{id}(E_{\tau_e^u})\dashv\vdash E_{\tau_e^u}$
を得る。右から恒等を合成した場合は
$E_{u(e(\boldsymbol x))}\dashv\vdash u(E_{e(\boldsymbol x)})\dashv\vdash u(G_e)=E_{\tau_e^u}$
となる（二つ目の比較には、$E_{e(\boldsymbol x)}\dashv\vdash G_e$ の導出を命題A.2で $u$ に沿って翻訳したものを用いる）。sort 写像も一致するため、左右の単位律が成り立つ。

**4. 結合律.**
三つの解釈 $u,v,w$ の合成では、関係式と定義域式の二つの括弧付けは、補題A.3の式の合成比較によってそれぞれ $w(v(u(r)))$、$w(v(u(D_p)))$ と相互に導出できる。操作グラフの二つの括弧付けについても、補題A.3のグラフ比較と式の合成比較により

```math
\begin{aligned}
E_{(w\circ v)(\tau_e^u)}
 &\dashv\vdash (w\circ v)(E_{\tau_e^u})
 \dashv\vdash w(v(E_{\tau_e^u})),\\
E_{w(v(\tau_e^u))}
 &\dashv\vdash w(E_{v(\tau_e^u)})
 \dashv\vdash w(v(E_{\tau_e^u}))
\end{aligned}
```

を得る（第二行の二つ目の相互導出では、$v$ に関するグラフ比較の導出を命題A.2で $w$ に沿って翻訳して用いる）。sort 写像も写像の結合律から等しい。したがって両合成は定義1.9の射として等しく、理論の圏 $\mathbf{Th}$ が得られる。□

[第1章](../ch01-atoms-laws-theories/) · [全体の構成](../)
