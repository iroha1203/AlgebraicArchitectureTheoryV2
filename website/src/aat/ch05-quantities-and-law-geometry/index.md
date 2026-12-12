---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 5: Relative Geometry Arising from Quantities and Laws — AAT Monograph"
heading: "Chapter 5: Relative Geometry Arising from Quantities and Laws"
eyebrow: "Part II · Chapter 5"
abstract: "Defines quantity models over a fixed state structure, constructs their universal quantities, residuals, and affine representing scheme, and studies pullback along structure morphisms and regular extension of native residuals."
description: "Chapter 5 of the AAT Monograph: fixed-structure quantity models, universal residuals, representability by affine schemes, recovery of ordinary affine geometry, pullback along structure morphisms, and classification of regular extensions."
order: 107
llmsLabel: "AAT Ch. 5: Quantities and Law Geometry"
sourcePath: "docs/aat/algebraic_geometric_theory/part_2/chapter_5_quantities_and_law_geometry.md"
---

Even while keeping the state structure fixed, the quantities observed and evaluated on it can be varied independently. In this chapter we first define quantities directly as functions, and construct the coordinate algebra, universal quantities, and universal residuals from the condition that these functions satisfy equational Laws. We next show that the resulting functor of quantity models is represented by an affine scheme, and that ordinary commutative algebra and nilpotent directions are recovered within this framework. Finally, we treat the pullback of quantities along structure morphisms and the classification problem of extending a native residual given merely as a function regularly to all coefficient rings.

## 5.1 Quantity Models over a Fixed Structure

We first fix the base ring $k$ and the state-side structure $S$. Note that in this chapter $S$ denotes a structure, as distinguished from the set of sorts denoted by $S$ in Chapter 1. The structure $S$ includes state carriers, operations, relations, and any required domains of partial operations, while the values of quantities are chosen independently of these.

**Definition 5.1 (Quantities with fixed domains and equational Laws).**
Let $J$ be a small indexing set of quantities, and for each quantity $j\in J$, let $D_j(S)$ be a small domain.

- A **candidate quantity model** over a $k$-algebra $R$ is a family of functions

  ```math
  q_j:D_j(S)\longrightarrow R\qquad(j\in J)
  ```

- For each equational Law $\ell$, we specify a small set of inputs $E_\ell(S)$ and two finite expressions $t_\ell,t'_\ell$ evaluated at each input. These expressions are built from coefficients in $k$, ring operations, and quantity applications $q_j(u)$, where $u$ is a term built from operations of the fixed structure $S$ that is defined on the specified Law inputs and returns an element of $D_j(S)$. The input set $E_\ell(S)$ and the values of the state terms $u$ do not depend on the choice of quantities.
- The Law $\ell$ requires that the equation $t_\ell(q,e)=t'_\ell(q,e)$ hold for every input $e\in E_\ell(S)$.

This definition corresponds to the case of the equational Laws introduced in Chapter 1 where the input set and required definedness conditions are determined solely by the fixed structure $S$. Thus the inputs are specified so that $E_\ell(S)=I_\ell^{(S,q)}=J_\ell^{(S,q)}$. When an antecedent contains a condition whose truth value changes as the quantities vary, or when the domain of a partial operation depends on the values of quantities, a separate presentation representing that condition is required.

We write $\mathrm{QMod}_S(R)$ for the set of families of candidate quantity models satisfying all required Laws. A ring homomorphism $\alpha:R\to R'$ induces a map $q_j\mapsto\alpha\circ q_j$ by composition. By structural induction on finite expressions, residuals are mapped directly by $\alpha$, so this sends models to models. The identity and composition laws follow from associativity of function composition, making $\mathrm{QMod}_S$ a functor from the category of $k$-algebras to the category of sets. At this stage, neither coordinate rings nor schemes have been used in the definition.

## 5.2 Universal Quantities, Residuals, and Generated Ideals

Next, in order to present the functor $\mathrm{QMod}_S$ algebraically, we assign a formal variable to each quantity and each input, and construct the ambient ring, universal quantities, and universal residuals.

**Construction 5.2 (Quantity coordinates and evaluation of native expressions).**
Let $L_S=\coprod_{j\in J}D_j(S)$ be the tagged indexing set combining quantity indices and domains, and construct the free module $Q_S$ and the polynomial ring $A_S$ by

**Equation (5.1)**

```math
Q_S=\bigoplus_{(j,x)\in L_S}k e_{j,x},\qquad
A_S=\mathrm{Sym}_k Q_S=k[t_{j,x}\mid(j,x)\in L_S]
```

Because the declaration name $j$ of the quantity is included in the index, distinct quantities having the same domain remain distinguished in coordinates. Define the **universal quantities** by $q_j^{\mathrm{univ}}(x)=t_{j,x}$. By evaluating the state terms appearing in the native expressions in the fixed structure $S$, replacing each quantity application by the corresponding variable $t_{j,x}$, and performing the ring operations, we define the **universal residuals** and the **residual ideal** by

**Equation (5.2)**

```math
\rho_\ell(e)=t_\ell(q^{\mathrm{univ}},e)-t'_\ell(q^{\mathrm{univ}},e)\in A_S,
\qquad I_S=(\rho_\ell(e)\mid\ell\text{ is required},\ e\in E_\ell(S))
```

Although each polynomial $\rho_\ell(e)$ involves only finitely many variables and terms, we do not assume that the total number of generators of the ideal $I_S$ is finite. In an expression that uses the same input multiple times, the same variable is used repeatedly. When recording residuals as a linear map, we write $C_k(E_\ell(S))\to A_S,\ e_\gamma\mapsto\rho_\ell(\gamma)$.

From these we define the ambient space $X_S$, the Law-constrained space $M_S$, and the closed immersion $i_S$ by

```math
X_S=\mathrm{Spec}\,A_S,\qquad M_S=\mathrm{Spec}(A_S/I_S),
\qquad i_S:M_S\hookrightarrow X_S
```

In preparation for subsequent geometric analysis, we retain the ambient ring $A_S$, the named family of residuals $(\rho_\ell(e))$, the ideal $I_S$, and the inclusion $i_S$ together as a package. When additional Laws are imposed, the ideal generated by their residuals is added to $I_S$.

The next lemma confirms that the universal residuals $\rho_\ell(e)$ accurately reproduce the difference of the native expressions in any concrete candidate quantity model $q$.

**Lemma 5.3 (Evaluation of native expressions and universal residuals).**
For any candidate quantity model $q=(q_j)$, the assignment $t_{j,x}\mapsto q_j(x)$ determines a unique $k$-algebra homomorphism $\mathrm{ev}_q:A_S\to R$, and for every Law $\ell$ and every input $e\in E_\ell(S)$,

**Equation (5.3)**

```math
\mathrm{ev}_q(\rho_\ell(e))
 =t_\ell(q,e)-t'_\ell(q,e)
```

Moreover, this equality is natural with respect to base change and substitution of definable state terms.

**Proof.**
The construction and universal property of the polynomial ring $A_S$ are given by [Lemma B.2](../appendix-b-coefficients-and-descent/), so the assignment $t_{j,x}\mapsto q_j(x)$ determines a unique $k$-algebra homomorphism $\mathrm{ev}_q$. The values of state terms are uniquely determined in advance on the fixed structure $S$; at the leaves of an expression—quantity applications $q_j(u)$ and scalar coefficients—evaluation via $\mathrm{ev}_q$ and direct evaluation agree by definition. Since the ring homomorphism $\mathrm{ev}_q$ preserves addition, negation, and multiplication, Equation (5.3) follows by structural induction on expressions.

For substitution into state terms, [Theorem 1.8](../ch01-atoms-laws-theories/) guarantees that the same input value is returned, so evaluation agrees. For base change along $\alpha:R\to R'$, both $\alpha\circ\mathrm{ev}_q$ and $\mathrm{ev}_{\alpha\circ q}$ return the same value at every leaf, and therefore agree on every expression. □

By this result, a point $A_S\to R$ recovers the concrete quantity Atoms $(j,x,q_j(x))$ carrying their declaration $j$ and input $x$. Every occurrence in a Law expression can be evaluated by the same structural induction. Because the coordinate variable $t_{j,x}$ retains both the declaration name and the input, distinct quantity Atoms whose values happen to coincide are never conflated.

## 5.3 Representability and Recovery of Ordinary Affine Geometry

Using Lemma 5.3, we immediately deduce that the functor of quantity models $\mathrm{QMod}_S$ is represented by the affine scheme $M_S=\mathrm{Spec}(A_S/I_S)$. We further give necessary and sufficient conditions for a morphism into the ambient space $X_S$ to factor through the Lawful locus $M_S$, and verify through concrete examples that ordinary commutative algebra and nilpotent directions arise naturally from this construction.

**Theorem 5.4 (Relative representability of quantity-Law models).**
For any small family of domains and Laws as in Definition 5.1, there are natural bijections for every $k$-algebra $R$:

**Equation (5.4)**

```math
\mathrm{QMod}_S(R)
\ \cong\ \mathrm{Hom}_{k\text{-}\mathrm{Alg}}(A_S/I_S,R)
\ \cong\ \mathrm{Hom}_k(\mathrm{Spec}\,R,M_S)
```

In particular, the quantities given by the residue classes $\overline t_{j,x}$ in $A_S/I_S$ form the universal model.

**Construction and proof.**
We first prove the first bijection. Given a quantity model $q\in\mathrm{QMod}_S(R)$, form the evaluation homomorphism $\mathrm{ev}_q:A_S\to R$ of Lemma 5.3. By Equation (5.3), satisfaction of all required Laws is equivalent to every generator $\rho_\ell(e)$ mapping to $0$, which by definition of the ideal is equivalent to all of $I_S$ mapping to $0$. Hence $\mathrm{ev}_q$ factors uniquely through a homomorphism on the quotient ring $A_S/I_S\to R$.

Conversely, given a homomorphism $v:A_S/I_S\to R$, set $q_j(x)=v(\overline t_{j,x})$. By Lemma 5.3 and the vanishing of the residue classes of the residuals, this $q$ satisfies all required Laws. The two constructions preserve the image of every variable and are therefore mutually inverse. Composition with a ring homomorphism $R\to R'$ agrees on every variable, establishing naturality. The second bijection and gluing over general schemes follow from [Lemma B.2](../appendix-b-coefficients-and-descent/). Finally, reading the identity ring homomorphism $\mathrm{id}_{A_S/I_S}$ yields the universal model. □

For a general test $k$-scheme $T$, quantities can be defined as maps into global sections $q_j:D_j(S)\to\Gamma(T,\mathcal O_T)$ subject to the same Laws. This is equivalent to specifying quantity models on each affine open subset that agree on overlaps, and gluing sections variable by variable produces a unique scheme morphism $T\to M_S$. Even when infinitely many quantities are present, gluing of sections is carried out independently for each variable.

**Theorem 5.5 (Unique factorization through the Lawful locus).**
For any test scheme $T$ and any morphism $p:T\to X_S$ into the ambient space, the following three conditions are equivalent:

1. Every required residual of the quantities read from $p$ is $0$ as a section of $\mathcal O_T$.
2. The ideal sheaf generated by the image of the pullback map $p^{-1}\widetilde I_S\to\mathcal O_T$ is $0$.
3. There exists a unique morphism of schemes $\bar p:T\to M_S$ such that $p=i_S\circ\bar p$.

**Proof.**
Applying Lemma 5.3 on each affine open subset $W\subseteq T$, the concrete residuals read from $p|_W$ coincide with $p^*\rho_\ell(e)$. Vanishing of all generators $p^*\rho_\ell(e)$ is equivalent to vanishing of the ideal they generate, so (1) and (2) are equivalent. On an affine open subset, this is also equivalent to the corresponding ring homomorphism factoring through the quotient $A_S/I_S$, which determines the factorization uniquely on each affine open. By uniqueness, these local factorizations agree on overlaps of affine opens and glue, giving (2) $\Rightarrow$ (3). Conversely, if (3) holds, the ring homomorphism corresponding to $i_S$ sends all generators of $I_S$ to $0$, yielding (1). □

Observe that Condition (2) uses the **image** of the map of ideal sheaves; it does not require the module pullback $p^*\widetilde I_S$ itself to be the zero module.

We next verify that this framework recovers all objects of ordinary affine geometry directly.

**Example 5.6 (Recovery of commutative algebras and symmetric algebras).**
For any commutative $k$-algebra $B$, consider a single quantity $q:B\to R$ whose domain is the underlying set of $B$, subject to the equational Laws

```math
q(b+c)=q(b)+q(c),\quad q(bc)=q(b)q(c),\quad
q(1)=1,\quad q(a1_B)=a
```

for all $b,c\in B$ and $a\in k$. The assignment $t_b\mapsto b$ defines a $k$-algebra homomorphism $A_B/I_B\to B$, and conversely $b\mapsto\overline t_b$ defines a $k$-algebra homomorphism $B\to A_B/I_B$ by the relations above. Both composites are the identity on every $b\in B$ and every generator $\overline t_b$, so $A_B/I_B\cong B$. Thus the affine scheme of every commutative algebra and all ring homomorphisms are recovered from this construction.

Similarly, for any $k$-module $N$, taking a quantity $q:N\to R$ and imposing additivity and preservation of scalar multiplication, $q(m+n)=q(m)+q(n)$ and $q(am)=a\,q(m)$, the quotient of the free module $k^{(N)}$ by these linear relations is $N$. The quotient of the polynomial ring by the same linear relations is the symmetric algebra $\mathrm{Sym}_k N$, as is verified by constructing mutually inverse algebra homomorphisms from the universal linear map $N\to\mathrm{Sym}_k N$ and the correspondence with the variables $t_m$.

**Example 5.7 (Inverses and nilpotent directions).**
Imposing the Law $xy=1$ on two quantities $x,y$ with one-point domains yields the coordinate ring $k[x,y]/(xy-1)\cong k[x,x^{-1}]$ (with the isomorphism given by $y\mapsto x^{-1}$ and $x^{-1}\mapsto y$). Imposing the Law $t^2=0$ on a single quantity $t$ with a one-point domain yields the coordinate ring $k[t]/(t^2)$. Above the point $t=0$ over a field, there exist all lifts $t\mapsto a\varepsilon$ over the ring of dual numbers $k[\varepsilon]/(\varepsilon^2)$. Thus, even when the state structure is fixed and discrete, infinitesimal directions arise on the quantity side.

In this example, it is crucial that we retain the ideal $I=(t^2)\subset k[t]$ inside the ambient ring $k[t]$ in advance. When the residual is evaluated at a point satisfying the Law, its value is $0$; yet if we construct the universal conormal module $I/I^2=(t^2)/(t^4)$ as a $k[t]/(t^2)$-module beforehand, $t^2$ remains as a generator. Tensoring it to the point $t=0$ yields $k$. Reconstructing $I/I^2$ from the zero ideal obtained after evaluation would lose this first-order normal information. What is handed on to Chapter 12 is not the zero value after evaluation, but the ambient ring, the universal residuals, and this universal ideal.

Note that the constant family of states $\underline D_k$, the parameter space of quantities $\mathrm{Spec}\,k[t_x\mid x\in D]$, and the module of functions on states $k^D=\mathrm{Hom}_k(k^{(D)},k)$ are three distinct objects with different roles. The construction of quantity models uses the dual of the direct sum representing arbitrary functions, and imposes no finite-support condition on the quantities themselves.

## 5.4 Structure Morphisms and Pullback of Quantities

In this section we construct the contravariant pullback of quantity models along a structure morphism $h:S\to S'$, and then examine the correspondence space when preservation of Law inputs is not imposed.

**Theorem 5.8 (Contravariant comparison of quantities via structure morphisms).**
Let $S,S'$ be two structures sharing the same quantity indexing set, Law indexing set, native expressions, and coefficients in $k$. Suppose a structure morphism $h:S\to S'$ in the sense of Chapter 2 induces maps $h_j:D_j(S)\to D_j(S')$ on quantity domains, and moreover that the componentwise pushforward of variable assignments along $h$ restricts to maps $h_\ell:E_\ell(S)\to E_\ell(S')$ on the specified input sets. Then there is a well-defined $k$-algebra homomorphism $\phi_h$ satisfying

**Equation (5.5)**

```math
\phi_h:A_S\longrightarrow A_{S'},\quad t_{j,x}\longmapsto t_{j,h_j(x)},
\qquad
\phi_h(I_S)\subseteq I_{S'}
```

which induces a morphism of schemes $M(h):M_{S'}\to M_S$ by taking $\mathrm{Spec}$ of the quotient homomorphism. Over any coefficient ring $R$, this morphism coincides with the pullback of quantities $q'_j\mapsto q'_j\circ h_j$, and it commutes with identities, composition, and base change.

**Proof.**
By the universal property of polynomial rings, the assignment $t_{j,x}\mapsto t_{j,h_j(x)}$ defines a unique $k$-algebra homomorphism $\phi_h:A_S\to A_{S'}$. Preservation of the definedness and values of state terms follows from [Theorem 1.8](../ch01-atoms-laws-theories/)(2) for structure morphisms. Combining this with Equation (5.5) for the images of quantity leaves and proceeding by structural induction on native expressions, we obtain $\phi_h(\rho_\ell(e))=\rho'_\ell(h_\ell(e))$ for all $\ell$ and all $e\in E_\ell(S)$. Hence the image under $\phi_h$ of every generator of $I_S$ lies in $I_{S'}$, inducing a quotient ring homomorphism $A_S/I_S\to A_{S'}/I_{S'}$ and its $\mathrm{Spec}$, a scheme morphism $M(h):M_{S'}\to M_S$. Reading this on any $R$-point sends every variable to $q'_j(h_j(x))$, matching the correspondence of Theorem 5.4. Commutativity with identities, composition, and base change is checked directly on each variable. □

Even when a structure morphism does not preserve Law inputs and carries only the maps $h_j:D_j(S)\to D_j(S')$ on quantity domains, $\phi_h:A_S\to A_{S'}$ is still defined in the same way and gives a morphism of ambient spaces $X_{S'}\to X_S$. In this situation, we can construct the correspondence space collecting pairs of models satisfying the Laws on both sides under pullback.

**Proposition 5.9 (Correspondence space enforcing equality of quantities).**
For $h$ carrying only the maps $h_j:D_j(S)\to D_j(S')$ on quantity domains, the affine scheme

```math
Z_h=\mathrm{Spec}\left(
 (A_S/I_S)\otimes_k(A_{S'}/I_{S'})\,\big/
 (\overline t_{j,x}\otimes 1-1\otimes\overline t_{j,h_j(x)})
 \right)
```

represents pairs $(q,q')$ of quantity models satisfying $q=h^*q'$ over every test scheme. The second projection $Z_h\to M_{S'}$ is a closed immersion, and

```math
Z_h\cong\mathrm{Spec}\bigl(A_{S'}/(I_{S'}+A_{S'}\phi_h(I_S))\bigr)
```

holds. Consequently, $Z_h$ is the graph of a morphism from all of $M_{S'}$ if and only if the inclusion $\phi_h(I_S)\subseteq I_{S'}$ holds.

**Proof.**
A ring homomorphism out of the tensor product $(A_S/I_S)\otimes_k(A_{S'}/I_{S'})$ represents a pair $(q,q')$ of quantity models, and the additional relations $\overline t_{j,x}\otimes 1-1\otimes\overline t_{j,h_j(x)}=0$ express precisely the matching condition $q_j(x)=q'_j(h_j(x))$. Using these relations to eliminate all left-hand variables in favor of the right-hand variables, the remaining relations on $A_{S'}$ coincide with the ideal generated by $I_{S'}$ and $\phi_h(I_S)$. The ring homomorphism corresponding to the second projection is the quotient map $A_{S'}/I_{S'}\twoheadrightarrow A_{S'}/(I_{S'}+A_{S'}\phi_h(I_S))$, so the second projection is a closed immersion. It is an isomorphism if and only if $\phi_h(I_S)\subseteq I_{S'}$. □

**Example 5.10 (When preservation of Law inputs is necessary).**
Take quantity domains $D(S)=\{a\}$ and $D(S')=\{b\}$ with the map $h(a)=b$. On the other hand, take independently specified Law input subsets $E(S)=\{a\}$ and $E(S')=\varnothing$, imposing $q(x)=0$ on inputs. Then $h$ transports the quantity domain, but does not transport Law inputs because the image $b$ of the Law input $a$ does not belong to $E(S')$. Consequently $M_S=\mathrm{Spec}\,k$ and $M_{S'}=\mathrm{Spec}\,k[t]$, and the closed immersion $Z_h\to M_{S'}$ cuts out the closed subscheme $t=0$. If the base ring $k$ is nonzero, pulling back the point $q'(b)=1$ of $M_{S'}$ fails to satisfy the Law of the source structure $S$.

Note that in the declaration-forgetting restriction morphisms of Chapter 3, one reads only the retained quantity variables and Law inputs. The corresponding ring homomorphism goes from the ring with fewer variables to the ring with more variables, and taking $\mathrm{Spec}$ reverses the direction to a morphism of schemes. By contrast, open restriction on the coefficient space is ring localization. For a declaration restriction that retains the same native expressions, the comparison morphism with base change is given by

```math
A_{S|U}\otimes_k R\longrightarrow A_S\otimes_k R,\qquad t_{j,x}\otimes r\longmapsto t_{j,x}\otimes r
```

Whether one restricts declarations first and then changes coefficients, or changes coefficients first and then restricts declarations, the images agree identically and the Law residuals are the same polynomials; hence the two operations commute on the quotient algebras as well. Open restriction on the coefficient space follows directly by taking $R$ to be a localized ring.

## 5.5 Coefficient Extension of Residuals

Up to this point, residuals were given from the outset as polynomials. Finally, when a native residual is given merely as a set-theoretic function $\varepsilon:D\to k$, we classify whether it can be extended regularly to all coefficient rings from a chosen tuple of quantities $q:D\to k^X$. Here we use the fact that any scalar operation natural across all coefficient rings is uniquely determined by a polynomial evaluated at the universal input.

**Theorem 5.11 (Classification of regular extensions).**
Fix any small sets $D,X$, a map $q:D\to k^X$ giving tuples of quantity values, and a native residual $\varepsilon:D\to k$. Index monomials in the variables of $X$ by exponent functions $m:X\to\mathbb N$ of finite support. For each finite set of monomials $F$, construct the affine scheme

**Equation (5.6)**

```math
E_F=\mathrm{Spec}\,
k[b_m\mid m\in F]/
\left(\sum_{m\in F}b_m m(q(d))-\varepsilon(d)\ \middle|\ d\in D\right)
```

Using the closed immersions $E_F\to E_{F'}$ for $F\subseteq F'$ that set the newly added coefficients to $0$, define the functor $E=\mathop{\mathrm{colim}}_F E_F$ on affine test rings. Then for every $k$-algebra $C$, $E(C)$ is in natural bijection with the set of families:

- families of maps $f_R:R^X\to R$, natural in all $C$-algebras $R$, such that $f_C(q(d)_C)=\varepsilon(d)_C$ for all $d\in D$.

In particular, $E(k)$ classifies all regular scalar extensions of the native residual $\varepsilon$.

**Proof.**
Fix an arbitrary $k$-algebra $C$ and consider a family of maps $(f_R:R^X\to R)$ natural in all $C$-algebras $R$. Evaluating $f$ at the universal tuple $(t_x)_{x\in X}$ in the polynomial ring $C[t_x\mid x\in X]$ yields a polynomial

```math
P=f_{C[t_x]}((t_x)_x)\in C[t_x\mid x\in X]
```

For any $C$-algebra $R$ and any tuple $r\in R^X$, there is a unique evaluation ring homomorphism $C[t_x]\to R$ sending $t_x\mapsto r_x$, so by naturality $f_R(r)=P(r)$. Conversely, evaluating any polynomial $P\in C[t_x]$ gives a natural family whose value at the universal tuple recovers $P$. Thus every natural scalar operation corresponds to a unique finite polynomial.

Next write this polynomial as $P=\sum_{m\in F}b_m m$. The agreement condition $P(q(d)_C)=\varepsilon(d)_C$ on the native inputs $q(d)_C$ is equivalent to each relation in Equation (5.6) vanishing. Two presentations of the same polynomial agree once moved to the union of their supports with missing coefficients padded by $0$. Hence the colimit $E(C)=\mathop{\mathrm{colim}}_F E_F(C)$ classifies all polynomials satisfying the condition without duplication. Since a ring homomorphism $C\to C'$ simply sends each coefficient $b_m$ forward, this bijection is natural in $C$ as well. □

Here "regular" means a regular function (i.e., a polynomial) on the entire quantity space $\mathrm{Spec}\,k[t_x]$. When additional Laws are imposed on the admissible values of quantities to restrict to a closed subscheme, one poses the analogous classification problem for functions on its coordinate ring. Theorem 5.11 classifies extensions to the full specified quantity space.

**Example 5.12 (Non-uniqueness and non-existence).**
Depending on the base ring and the data, regular extensions may fail to be unique or fail to exist. We give four representative behaviors:

- **Non-uniqueness over a finite field**: Take $k=\mathbb F_p$, $D=k$, $X=\{x\}$, $q(d)=d$, and $\varepsilon(d)=d$. Both polynomials $P=t$ and $P=t^p$ give points of $E(k)$, yet at the input $t=\eta$ in the dual numbers $k[\eta]/(\eta^2)$ their values are $\eta$ and $0$ respectively, so they differ as coefficient extensions.
- **Non-existence over an infinite field**: Take $k=\mathbb Q$ with the same $D,q,X$, and define the residual by $\varepsilon(0)=1$ and $\varepsilon(d)=0$ for $d\ne 0$. Any extending polynomial would have infinitely many roots and must therefore be the zero polynomial, contradicting the value $1$ at $0$ (the bound on the number of roots follows by dividing a polynomial with root $a$ by $t-a$ and inducting on degree). Hence $E(\mathbb Q)=\varnothing$.
- **Uniqueness and vanishing ideal when reading all inputs**: When all inputs are read, i.e., $D=k^X$ and $q=\mathrm{id}$, if $k$ is an infinite field then an extension is unique if it exists. Indeed, the difference of two extensions involves only finitely many variables, so inducting the single-variable root-count argument variable by variable shows it is the zero polynomial. Over a finite field $k=\mathbb F_N$ of order $N$, on the other hand, the ideal of polynomials vanishing at all inputs is $(t_x^N-t_x\mid x\in X)$: dividing successively by the monic polynomials $t_x^N-t_x$ for the finitely many variables that appear yields a remainder of degree strictly less than $N$ in each variable, which vanishes at all inputs and hence is $0$ by the single-variable root count and induction.
- **Absence of $k$-points versus non-emptiness of the scheme over a general base ring**: Existence of an extension is detected by $E(k)\ne\varnothing$ and uniqueness by $|E(k)|=1$, but over a general base ring the absence of $k$-points does not imply that the scheme is empty. For example, take $k=\mathbb Z$, $D=\mathbb Z$, $X=\{x\}$, $q(n)=2n$, $\varepsilon(n)=n$, and $F=\{t\}$. All matching equations are equivalent to $2b-1=0$, so $E_F=\mathrm{Spec}\,\mathbb Z[1/2]$ is nonempty as a scheme yet has no $\mathbb Z$-points.

The classification of Theorem 5.11 also directly detects insufficient information in the chosen tuple of quantities: if there exist $d,d'$ with $q(d)=q(d')$ and $\varepsilon(d)\ne\varepsilon(d')$, then no polynomial can return two distinct values on the same input, so $E(k)$ is empty. Moreover, when comparing extensions across multiple contexts, the condition that the pullback of native expressions via Theorem 5.8 agrees with the extending polynomial can be imposed as coefficient equations at the universal tuple.

[Part II](../) · [Notation](../notation/) ·
[Next chapter: Families of Structures and Moduli of Realizations](../ch06-families-and-moduli/)
