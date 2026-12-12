---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 6: Families of Structures and Moduli of Realizations — AAT Monograph"
heading: "Chapter 6: Families of Structures and Moduli of Realizations"
eyebrow: "Part II · Chapter 6"
abstract: "Varies finite locally free module realizations and primitive operations themselves: proves fppf descent, constructs marked-realization schemes by gluing basis charts, presents unmarked realizations as quotient algebraic stacks, builds relative Spec for quantities and Laws over the stack, and gives a Grassmannian presentation of minimal realizations."
description: "Chapter 6 of the AAT Monograph: families of realizations, fppf descent, generator markings and basis charts, quotient stack presentation, relative Spec of quantities and Laws, and Grassmannian moduli of minimal realizations."
order: 108
llmsLabel: "AAT Ch. 6: Families and Moduli"
sourcePath: "docs/aat/algebraic_geometric_theory/part_2/chapter_6_families_and_moduli.md"
---

In Chapter 5 we varied quantities while keeping the state structure fixed; in this chapter we vary the state modules and primitive operations themselves. If named generators are specified in advance, one can construct charts over open subsets where chosen generators form a basis and glue them into a scheme. If the choice of generators is forgotten, automorphisms of the structure remain, so the family of realizations must be treated as a groupoid. In this chapter we construct charts from the coefficients of primitive operations, prove coefficient descent, and sequentially construct the scheme presentation, the quotient stack presentation, and the relative $\mathrm{Spec}$ of quantities over the family of structures.

## 6.1 Families of Coefficient Realizations and Isomorphisms

We first extract the groupoid of isomorphisms from the coefficient semantic category constructed in Chapter 4, and establish the finite locally free tensor realizations, the Laws on them, and their coefficient descent used throughout this chapter.

**Definition 6.1 (Families of realizations and polynomial inputs).**
From the semantic category $\mathcal A_{\mathbb T,\sigma}(U,R)$ of a realization scheme $\sigma$ for which base change and its coherence have been proved in Chapter 4, take the maximal subgroupoid with the same objects and with morphisms restricted to isomorphisms:

```math
\mathcal M_{\mathbb T,\sigma}(U,R)
 =\mathcal A_{\mathbb T,\sigma}(U,R)^{\simeq}
```

By the unit and associativity isomorphisms of base change, this forms a pseudofunctor on the category of $k$-algebras. We also retain the full semantic category; families of changes including non-invertible morphisms are constructed separately in Chapter 7.

As concrete input for this chapter, we fix a finite set of sorts $S_0$, a rank $n_s\ge 0$ for each sort $s\in S_0$, a small family of operations, and a small family of Laws. Each operation $e:(s_1,\ldots,s_d)\to t$ has finite arity. An independent realization over a test scheme $T$ consists of a finite locally free $\mathcal O_T$-module $E_s$ of rank $n_s$ assigned to each sort, together with a family of $\mathcal O_T$-linear maps

**Equation (6.1)**

```math
\mu_e:\bigotimes_{i=1}^d E_{s_i}\longrightarrow E_t
```

(a $0$-ary operation is a map $\mathcal O_T\to E_t$, i.e., a designated section). A Law is given as an equality between two tensor expressions of the same input and output types, where tensor expressions are built from identities, permutations, primitive operations, tensor products, composition, finite sums, and scalar multiples from $k$ (when designated generators are present, they may be used in expressions as $0$-ary structure maps). The category of realizations satisfying all required Laws and all $\mathcal O_T$-linear maps preserving the operations is the semantic category, and its maximal subgroupoid consisting of isomorphisms is written $\mathrm{Real}_{\boldsymbol n}(T)$.

The tensor-expression Laws above correspond to the base-change-stable case treated in [Proposition 4.10](../ch04-coefficient-realizations/). In addition, we handle polynomial Laws in which the same variable appears repeatedly by the following rules:

- **Syntax and semantics of polynomial Laws**: Terms are built from the primitive operations above, variables, designated sections, sums, and scalar multiples from $k$, and the same variable may occur multiple times. A polynomial Law holds if the two sides agree on all local inputs after pullback to any test scheme.
- **Coefficient expansion on a free chart**: On a chart where the carriers are free, write each input as $v_i=\sum_a z_{ia}e_{ia}$, and expand the residual (the difference of the two sides) as a polynomial in the formal variables $z_{ia}$. Satisfaction of the polynomial Law is equivalent to the vanishing of all monomial coefficients in every output component (sufficiency follows by substituting concrete values; necessity follows by passing to the polynomial extension of the coefficient ring and evaluating at the universal input).
- **Coordinate independence**: Under input basis changes $e'_i=e_i C_i$ and output basis change $C_o$, the residual polynomial transforms as $r'(z)=C_o^{-1}r(C_1 z_1,\ldots,C_d z_d)$ (by the preservation formula for primitive operations and structural induction for compound terms). Hence each transformed coefficient is a finite linear combination of the original coefficients, and symmetrically for the inverse basis change, so the ideal generated by all monomial coefficients is independent of the choice of basis. This calculation commutes with any ring homomorphism.

Hereafter, we take as residuals the components for tensor-expression Laws, and all monomial coefficients above for polynomial Laws.

Base change along a ring homomorphism $R\to R'$ is defined by $E_s\mapsto E_s\otimes_R R'$, and along a general morphism of schemes by pullback of sheaves. Operations and tensor expressions commute with pullback by calculation on pure tensors, and polynomial Laws commute with pullback by the coefficient-transformation calculation above, so Laws are preserved. Coherence of the unit and associativity isomorphisms follows from the calculations in Construction 4.8.

We next prove that this family of realizations satisfies effective descent not only for Zariski covers but also for fppf covers, and therefore forms a stack.

**Lemma 6.2 (Coefficient descent of modules, operations, and morphisms).**
The realizations above and all structure-preserving morphisms satisfy effective descent with respect to Zariski covers and fppf covers. That is, any realization given over a cover together with isomorphisms on overlaps satisfying the cocycle condition comes from a global realization, and any family of local morphisms compatible with the isomorphisms comes from a unique global morphism. In particular, its maximal subgroupoid $\mathrm{Real}_{\boldsymbol n}$ is an fppf stack.

**Proof.**
By [Lemma B.4](../appendix-b-coefficients-and-descent/), for a faithfully flat ring homomorphism, modules and all linear maps are constructed via equalizers and recover the original data upon scalar extension. By Lemma B.5, finite local freeness and rank also descend. Descending the module $E_s$ of each sort by this construction and forming the descent datum on their tensor products, each local operation $\mu_e$ is a morphism of descent data by commutativity with the local isomorphisms, and therefore descends uniquely to a global operation.

We check descent of Laws. Since evaluation of tensor expressions commutes with pullback, the difference of the two sides of a Law vanishes over the cover, and hence vanishes globally by faithfulness of a faithfully flat map. For polynomial Laws, applying the same faithfulness to all monomial coefficients of the residual on charts that trivialize the carriers, together with the coordinate independence established above, yields global satisfaction.

For morphisms, local structure-preserving morphisms descend uniquely as module maps, and the commutativity equations for preserving operations descend by the same faithfulness. For local morphisms admitting inverses, the inverses descend likewise and are global inverses by uniqueness of composition. Passing to general schemes and fppf covers follows by affine localization as in Appendix B.3. Together, these establish both effectiveness of objects and the sheaf condition for morphisms. □

We also verify commutativity between restriction in the declaration direction and restriction in the coefficient direction. Declaration restriction forgets part of the declarations as in [Chapter 3](../ch03-contexts-and-local-models/), while coefficient restriction is the tensoring and pullback above. For an inclusion of declarations $U\subseteq W$, both orders yield $f^*E_s$ on retained sorts and $f^*\mu_e$ on retained operations, and morphisms map to the pullbacks of the retained components. These identity comparisons commute with the unit and associativity isomorphisms of tensoring, so the two directions commute up to natural isomorphism. For objects constructed by descent, the same comparison isomorphism follows from uniqueness in Lemma B.4.

## 6.2 Generators and Basis Charts

Because families of realizations generally possess nontrivial automorphisms, they cannot always be represented directly by a scheme. We therefore first equip each carrier with a tuple of named generators to eliminate automorphisms, and construct an affine chart for each choice of generators forming a basis.

**Definition 6.3 (Realizations with generators and realizations with bases).**
Fix an integer $m_s\ge n_s$ for each sort $s\in S_0$. A **realization with generators** is a realization as in Definition 6.1 equipped with a surjection for each sort:

```math
\pi_s:\mathcal O_T^{m_s}\twoheadrightarrow E_s
```

We call this family of surjections $(\pi_s)$ a **generator marking** (or simply **marking**). An isomorphism of marked realizations is an isomorphism preserving all operations and the markings $\pi_s$. We write $\mathrm{Mark}_{\boldsymbol m,\boldsymbol n}(T)$ for the set of isomorphism classes.

That this forms a set in a fixed universe is verified as follows. From a marking one extracts the kernel submodule sheaf $\ker\pi_s\subseteq\mathcal O_T^{m_s}$ for each sort, and describes the object by the operations on the quotient. The families of submodules and restrictions over a small affine open basis, together with sheaf morphisms, all form sets. Moreover, any automorphism $a_s$ preserving the marking satisfies $a_s\pi_s=\pi_s$, so by surjectivity of $\pi_s$ it must be the identity. Hence the groupoid of marked realizations is equivalent to the set of isomorphism classes $\mathrm{Mark}_{\boldsymbol m,\boldsymbol n}(T)$. In particular, over an affine scheme $T=\mathrm{Spec}\,R$, an object can also be described by the kernels $K_s=\ker\pi_s\subseteq R^{m_s}$ together with the operations on the quotients $R^{m_s}/K_s$ (since $R^{m_s}/K_s\cong E_s$ preserves the marking, and conversely any marking-preserving isomorphism leaves the kernel unchanged).

A realization equipped with isomorphisms $b_s:\mathcal O_T^{n_s}\xrightarrow{\sim} E_s$ is called a **realization with bases**. A basis is the special case of a marking with $m_s=n_s$, whereas a general marking may include redundant generators beyond a basis.

When performing base change of the kernel presentation along a ring homomorphism $R\to R'$, one first tensors the quotient module and then takes the kernel. Over an affine base, $E_s$ is finitely generated projective, so the short exact sequence $0\to K_s\to R^{m_s}\to E_s\to 0$ splits. Hence $K_s\otimes_R R'\to (R')^{m_s}$ is injective and its quotient is isomorphic to $E_s\otimes_R R'$. Thus the kernel presentation and the tensor presentation agree even under non-flat base change.

**Construction 6.4 (Equations after choosing a basis).**
For each sort $s\in S_0$, choose an order-preserving index subset $I_s$ of size $n_s$ among the $m_s$ named generators, and call the tuple $I=(I_s)_{s\in S_0}$ a **chart index**. Write $P_s^I=(p_{s,aj})$ for the generator matrix with respect to the basis given by the $n_s$ chosen generators: the selected columns $j\in I_s$ form the identity matrix, while the entries $p_{s,aj}$ of the remaining columns $j\notin I_s$ are independent variables. To each primitive operation $\mu_e$ we also assign independent variables $c_{e,b;a_1,\ldots,a_d}$ for its coefficients in this basis.

Expand both sides of each Law in these coefficients, taking all residual components over input and output basis elements for tensor-expression Laws, and all monomial coefficients in every output component for polynomial Laws by the rule of Section 6.1. Define the ambient ring $A_I$, the residual ideal $J_I$, the quotient ring $B_I$, and the affine chart $U_I$ by

**Equation (6.2)**

```math
A_I=k[p_{s,aj}\ (j\notin I_s),\ c_{e,b;\boldsymbol a}],\qquad
J_I=(\text{residual components or all monomial coefficients of required Laws}),\qquad B_I=A_I/J_I,\qquad U_I=\mathrm{Spec}\,B_I
```

While the number of sorts, each rank, and the arity of each operation are finite, the families of operations and Laws may be arbitrary small sets. Each component of a tensor expression is a polynomial, since composition is expressed by finite sums of products and tensor product by products of coefficients. Over the quotient ring $B_I$ of Equation (6.2), one concretely constructs the universal free modules, surjective matrices $P_s^I$, and primitive operations.

This affine chart $U_I$ represents the functor of independent marked realizations for which the generators indexed by $I_s$ form a basis everywhere. Indeed, from any such realization one reads off the coefficients in that basis, and conversely from any ring homomorphism $B_I\to R$ one constructs free modules and operations over $R$. By structural induction on tensor expressions and the universal-input computation for polynomial Laws, satisfaction of the Laws is equivalent to vanishing of all generators of the residual ideal, and these two operations are mutually inverse. Because isomorphisms preserving the marking are unique, passing to isomorphism classes loses no information. As in the representability proofs of Chapter 5, naturality with respect to coefficient homomorphisms is verified by comparing the images of all variables.

## 6.3 Gluing Charts and the Universal Realization

Each affine chart $U_I$ obtained in Construction 6.4 represents the locus where a specific choice of generators forms a basis. In the next theorem we glue the charts along open isomorphisms given by change of basis between different choices of generators, obtaining a scheme $M_{\boldsymbol m,\boldsymbol n}$ representing arbitrary marked realizations.

**Theorem 6.5 (Scheme presentation of marked realizations).**
From the primitive inputs of Definitions 6.1 and 6.3, one can construct a scheme $M_{\boldsymbol m,\boldsymbol n}$ together with a universal realization over it such that for every test $k$-scheme $T$, there is a natural bijection

```math
\mathrm{Hom}_k(T,M_{\boldsymbol m,\boldsymbol n})
\ \cong\ \mathrm{Mark}_{\boldsymbol m,\boldsymbol n}(T)
```

Here $M_{\boldsymbol m,\boldsymbol n}$ is obtained by gluing the affine charts $U_I$ of Construction 6.4 along the open isomorphisms induced by change of basis of the generators.

**Construction and proof.**
We first construct the overlaps and transition isomorphisms between charts. On the $I$-chart, let $C_s=P_s^I[J_s]$ be the square matrix formed by the columns belonging to another choice $J_s$. The condition that these columns form a new basis is that $\det C_s$ be invertible for every $s\in S_0$, so the overlap with the $J$-chart is given by the basic open subset $D(d_{IJ})$, where $d_{IJ}=\prod_{s\in S_0}\det C_s$ (here we use finiteness of the set of sorts $S_0$; for a sort of rank $0$, we take the determinant to be $1$). Over this open subset, the new generator matrices and operation coefficients are expressed by

**Equation (6.3)**

```math
P_s^J=C_s^{-1}P_s^I,\qquad
\mu_e^J=C_t^{-1}\mu_e^I(C_{s_1}\otimes\cdots\otimes C_{s_d})
```

Since $C_s^{-1}$ is obtained by dividing the adjugate matrix by the determinant, Equation (6.3) defines a ring homomorphism between the localized rings. For any tensor expression $w$, syntactic induction gives $w^J=C_{\mathrm{out}}^{-1}w^I C_{\mathrm{in}}$ (adjacent factors $C C^{-1}$ cancel inside compositions, and tensor products and sums preserve this transformation rule). Hence residuals obey the same transformation law, so each transformed residual component is a linear combination of the original residual components. The same holds for the inverse change of basis, so the localized residual ideals coincide. For polynomial Laws, the variable-change computation of Section 6.1 similarly matches the ideals generated by all monomial coefficients. Thus Equation (6.3) induces an open isomorphism on the quotient rings. Moreover, for a third choice $K_s$, $P_s^J[K_s]=C_s^{-1}P_s^I[K_s]$ implies $\det(P_s^J[K_s])=\det(C_s)^{-1}\det(P_s^I[K_s])$, so the overlap with the $K$-chart corresponds precisely under this isomorphism.

Next we perform the gluing. The direct change-of-basis matrix for $I\to K$ equals the product of the change-of-basis matrices for $I\to J$ and $J\to K$. Substituting into Equation (6.3), associativity of matrix multiplication yields the same coefficients as the direct change, so the triple-overlap cocycle condition and mutual-inverse condition hold. By [Lemma B.6](../appendix-b-coefficients-and-descent/), the open charts $U_I$ glue into a scheme $M_{\boldsymbol m,\boldsymbol n}$, and the universal modules, surjective markings, and primitive operations glue via the same changes of basis. Because the Laws hold on each chart, they hold globally.

Finally we verify representability. Given an independent marked realization $(E_s,\pi_s,\mu_e)$ over a test scheme $T$, over the residue field of each point the generators of $\pi_s$ span $E_s$, so at each point one can select $n_s$ columns forming a basis. Locally trivializing the finite locally free module $E_s$, the same condition is cut out by the nonvanishing of the corresponding minor, hence defines an open subset. Taking a common neighborhood over the finitely many sorts, these open subsets $T_I$ cover all of $T$. Reading off coefficients on each $T_I$ yields morphisms $T_I\to U_I$ by Construction 6.4, which are identified on overlaps via Equation (6.3) and therefore glue to a morphism $T\to M_{\boldsymbol m,\boldsymbol n}$. Conversely, pulling back the universal realization on $M_{\boldsymbol m,\boldsymbol n}$ to $T$ yields a marked realization. These two constructions are mutually inverse on each chart, and hence globally by uniqueness of marking-preserving isomorphisms. All operations commute with base change. □

**Example 6.6 (Rank-$1$ quotients with two generators and local bases).**
Consider a single module of rank $1$ with two generators and no operations. On the chart where the first generator is a basis, the generator matrix is $(1,u)$; on the chart where the second generator is a basis, it is $(v,1)$. On the overlap, $u$ is invertible and $v=u^{-1}$, yielding the projective line $\mathbb P^1_k$ obtained by gluing two affine lines. Imposing the Law $N=0$ on a designated unary operation yields the same scheme.

As a concrete instance, consider the surjection $(2,3):\mathbb Z^2\to\mathbb Z$. Since $-2+3=1$, this is surjective, yet neither generator is a basis over $\mathbb Z$. However, over the open subset $D(2)$ the first generator is a basis giving the matrix $(1,3/2)$, and over $D(3)$ the second generator is a basis giving $(2/3,1)$. These two open subsets cover all of $\mathrm{Spec}\,\mathbb Z$ and glue on the overlap via $(3/2)^{-1}=2/3$. Thus a single global marking need not lie globally inside a single basis chart.

## 6.4 Frames, Automorphisms, and Quotient Stacks

Next we forget the choice of generators and present the original family of realizations $\mathrm{Real}_{\boldsymbol n}$ as a quotient stack. We first clarify the basic terminology concerning stacks and smoothness used in this section.

- **Algebraic stacks and algebraic spaces**: An fppf stack whose diagonal morphism is representable by algebraic spaces and which admits a smooth surjection from a scheme (called an **atlas**) is called an **algebraic stack**. Here an **algebraic space** is the fppf sheaf quotient of a scheme by an étale equivalence relation (for the stacks treated below, we show in fact that the diagonal is representable by schemes).
- **Smoothness and representability**: A morphism of schemes is **smooth** if it is locally of finite presentation and admits local liftings against nilpotent closed immersions. We use as standard facts of scheme theory that smooth morphisms are flat and that smoothness is stable under base change and fppf-local on the target. In this chapter, a **representable morphism** means a morphism whose pullback to any scheme is a scheme, and its smoothness is defined by the smoothness of the pulled-back morphisms of schemes.

In this section we fix operations and Laws that do not mention generator names, treating markings as free additional data. Let $X_{\boldsymbol n}$ be the affine scheme determined solely by choosing a basis for every sort, with the coefficients of primitive operations and residuals of Laws (corresponding to $m_s=n_s$ in Construction 6.4). Let $G_{\boldsymbol n}=\prod_{s\in S_0}\mathrm{GL}_{n_s,k}$ be the product of general linear groups, and define a right action of $G_{\boldsymbol n}$ on $X_{\boldsymbol n}$ by

**Equation (6.4)**

```math
(\mu\cdot g)_e=g_t^{-1}\mu_e(g_{s_1}\otimes\cdots\otimes g_{s_d})
```

Since residuals of tensor expressions transform by the same formula and residuals of polynomial Laws transform by the coefficient formula of Section 6.1, this action preserves the zero locus $X_{\boldsymbol n}$ of the Laws. The right-action axioms $(\mu\cdot g)\cdot h=\mu\cdot(gh)$ and the unit law follow directly from associativity of matrix multiplication.

**Theorem 6.7 (Realization groupoid and quotient stack).**
Over all test schemes, there is a natural equivalence of groupoids

```math
\mathrm{Real}_{\boldsymbol n}\ \simeq\ [X_{\boldsymbol n}/G_{\boldsymbol n}]
```

The objects of the right-hand side are pairs consisting of a right $G_{\boldsymbol n}$-torsor $P\to T$ and a right-equivariant morphism $P\to X_{\boldsymbol n}$, and morphisms are torsor isomorphisms compatible with both maps (here a torsor means one that is fppf-locally isomorphic to $G_{\boldsymbol n}\times T$). This stack is an algebraic stack, with the scheme $X_{\boldsymbol n}$ of based realizations providing a smooth surjective atlas. Moreover, the morphism forgetting the marking

```math
M_{\boldsymbol m,\boldsymbol n}\longrightarrow\mathrm{Real}_{\boldsymbol n}
```

is representable, smooth, and surjective.

**Construction and proof.**
We first construct a torsor and equivariant morphism from a realization $E=(E_s,\mu_e)$. To each realization $E$, associate the sheaf of frames

```math
P_E=\prod_s\mathrm{Isom}_{\mathcal O_T}(\mathcal O_T^{n_s},E_s)
```

Locally trivializing $E_s$, $P_E$ becomes the scheme of invertible matrices and glues via changes of basis, so it is represented by a scheme. Defining the right action by $b\cdot g=b\circ g$, any two frames are related by a unique invertible matrix, so $P_E\to T$ is a Zariski-locally trivial right $G_{\boldsymbol n}$-torsor. Reading off the coefficients of the operations in each frame yields a right-equivariant morphism $P_E\to X_{\boldsymbol n}$ by Equation (6.4).

Conversely, given a right $G_{\boldsymbol n}$-torsor $P\to T$ and a right-equivariant morphism $P\to X_{\boldsymbol n}$, over an fppf cover trivializing the torsor we construct free modules and operations from the values of the equivariant morphism. On overlaps of the cover, the transition matrices of the torsor satisfy the cocycle condition and the equivariance condition is precisely Equation (6.4), so Lemma 6.2 descends the modules and operations to a realization over $T$. A torsor isomorphism yields invertible matrices between local frames that descend to a module isomorphism preserving operations, and conversely an isomorphism of realizations induces a torsor isomorphism on frames. Over local trivializations the two composites are the identity, and uniqueness of morphism descent yields natural global mutual inverses. This matches not only objects but all isomorphisms.

Next we verify the algebraic stack conditions. The sheaf of isomorphisms between two realizations $E,F$ is the closed subscheme of the scheme $\prod_s\mathrm{Isom}(E_s,F_s)$ cut out by the component equations for preserving operations. Since this construction is compatible with base change, the diagonal morphism is representable by schemes. Furthermore, the pullback of $X_{\boldsymbol n}$ along any test morphism $T\to\mathrm{Real}_{\boldsymbol n}$ is the frame scheme $P_E$. Each $\mathrm{GL}_{n_s}$ is the open subscheme of affine space $\mathbb A^{n_s^2}$ where the determinant is invertible, hence is smooth and of finite presentation; by finite products and local trivialization, $P_E\to T$ is smooth and surjective. Combined with the stack condition of Lemma 6.2, all algebraicity conditions—representable diagonal and smooth atlas—are satisfied.

Finally we establish the properties of the forgetful morphism. Pulling back $M_{\boldsymbol m,\boldsymbol n}\to\mathrm{Real}_{\boldsymbol n}$ along a realization $E/T$ yields the scheme classifying surjections $\mathcal O_T^{m_s}\twoheadrightarrow E_s$ for each sort. This is the open subscheme of the finite-rank vector bundle of all linear maps where the ideal generated by maximal minors is the unit ideal. Over a local frame a surjective matrix always exists, so the morphism is surjective, and being an open subscheme of a vector bundle it is smooth. This proves the claims for the forgetful morphism. □

Note that in the forgetful morphism of Theorem 6.7, the marking is treated as free additional generators. If further Laws are imposed on the marking itself, the morphism restricts to the subscheme cut out by those equations, and smoothness and surjectivity must be examined separately with respect to those equations.

**Automorphisms.**
The automorphism group scheme of a realization $E$ is the subgroup scheme of $\prod_s\mathrm{GL}(E_s)$ consisting of tuples satisfying $a_t\mu_e=\mu_e(\bigotimes_i a_{s_i})$ for every operation $e$. In a frame this is the stabilizer for the action of Equation (6.4), and under a change of frame it transforms by conjugation. By contrast, when a marking is retained, surjectivity in Definition 6.3 forces the only automorphism to be the identity. The realization groupoid that retains automorphisms and the set of isomorphism classes are fundamentally distinct objects.

**Example 6.8 (Automorphisms of a rank-$1$ module and nilpotent operations).**
For a single module of rank $1$ with no operations, we have $X=\mathrm{Spec}\,k$ and $G=\mathbb G_m$, so the stack of unmarked realizations is the classifying stack $B\mathbb G_m$. The scheme $\mathbb P^1_k$ of Example 6.6 classifies choices of two generators, and forgetting them maps to this stack $B\mathbb G_m$. The automorphisms of a rank-$1$ module (line bundle) are all invertible scalars.

Next, imposing the Law $N^2=0$ on a unary operation $N$ of rank $1$, the coefficient $z$ in a basis satisfies $z^2=0$, giving $X=\mathrm{Spec}\,k[z]/(z^2)$. Since conjugation in rank $1$ is trivial, the realization stack is $[X/\mathbb G_m]$. Taking the realization over a field $k$ with $N=0$, all $N=a\varepsilon$ over the dual numbers are lifts of it; these are infinitesimal directions arising from the equations of the universal operation.

For finite locally free realizations whose ranks are not fixed in advance, the rank of each sort is locally constant on the base scheme. Because the set of sorts is finite, the base scheme decomposes into clopen parts on which the rank tuple $\boldsymbol n$ is constant. Hence the family combining all ranks is represented by the disjoint union $\coprod_{\boldsymbol n\in\mathbb N^{S_0}}\mathrm{Real}_{\boldsymbol n}$, with basis charts and atlases constructed component by component. When the numbers of generators $\boldsymbol m$ are fixed, only the components with $\boldsymbol n\le\boldsymbol m$ occur.

## 6.5 Relative Spec and Conditions for Representability

Finally, we place the quantities and Laws of Chapter 5 over the family of structures constructed in the preceding sections. To do this, one must keep explicit track of the **type** of each quantity: arbitrary functions on a fixed set, linear quantities on a module, and multilinear quantities each have different input types and base-change rules.

**Definition 6.9 (Base of structures and primitive types of quantities and Laws).**
Let $\mathbb T_{\mathrm{str}}$ be the structural theory prior to adjoining quantities. We work in the setting where its groupoid of coefficient realizations $\mathcal M_{\mathbb T_{\mathrm{str}},\sigma}$ is an fppf stack admitting a representable fppf surjection $p:X\to\mathcal M_{\mathbb T_{\mathrm{str}},\sigma}$ from a scheme $X$, and write $\mathcal B_\sigma$ for this base stack (representable means that the fiber product with any scheme morphism $T\to\mathcal B_\sigma$ is a scheme; in particular, $X\times_{\mathcal B_\sigma}X$ is also a scheme). For finite locally free realizations we may take $\mathcal B_\sigma=\mathrm{Real}_{\boldsymbol n}$, for which Lemma 6.2 and Theorem 6.7 supply these conditions and the cover $p$.

The primitive carriers of the base structure are given as follows:

- **Module-side carriers**: Quasi-coherent modules $E_s$ that tensor under base change, together with multilinear operations on them and designated sections.
- **Set-side carriers (when used)**: Sheaves of sets $D_j$ that pull back under base change, splitting into constant sheaves of sets over an fppf refinement of $X$, with their operations, relations, and Law inputs specified over the same refinement as set maps and subsets (this includes fixed sets and the locally split copying structures of Chapter 4).

Isomorphisms of structures preserve all of these primitive maps. Quantities below are defined as additional data over this base structure.

**Quantity types** are specified by the following rules. The basic linear input types are $\mathcal O$, $E_s$, and the free types generated by the elements of $D_j$; from these one may form small direct sums and finite tensor products. When imposing linear relations, one specifies two such types $P_1,P_0$ and a linear expression $d:P_1\to P_0$ built from primitive maps, and requires $q\circ d=0$. Admissible syntactic constructors for linear expressions are primitive multilinear operations viewed as maps from tensor products, linearizations of set maps, identities, permutations, direct-sum inclusions, tensor products, composition, finite sums, and scalar multiples from $k$ (maps out of a direct sum are specified on each summand, and images of free generators are finite sums; any primitive linear relation map may also be declared as a structural operation).

The semantics of such a quantity is an assignment of values to generators, or a designated linear or multilinear map, annihilating the specified linear relations when present (for multiple quantities, take the direct sum of their types). Expanding a type into generators and relations over each affine splitting chart $\mathrm{Spec}\,R$ yields a presentation with fixed indexing sets $H_0,H_1$:

**Equation (6.5)**

```math
R^{(H_1)}\xrightarrow{d_b}R^{(H_0)}\longrightarrow Q_b\longrightarrow 0
```

where the columns of relations are finite sums, and base change tensors this presentation directly. Neither the generators nor the relations need be finite in number. Note that this tensor rule is clearly distinguished from re-adding all elements of a module over a new coefficient ring as fresh free generators.

| Quantity type | Constructed $Q_b$ | Correspondence from quantity values |
| --- | --- | --- |
| Arbitrary function on a fixed set $D_j$ | $\bigoplus_{j,x\in D_j}R e_{j,x}$ | $e_{j,x}\mapsto q_j(x)$ |
| Linear quantity on $E$ | $E$ | The quantity itself is a linear map |
| Multilinear quantity on $E_1,\ldots,E_d$ | $E_1\otimes_R\cdots\otimes_R E_d$ | Assigns the value on each tuple to its pure tensor |
| Quantity annihilating $d:P_1\to P_0$ | $\mathrm{coker}\,d$ | Values on $P_0$ vanish on $\mathrm{im}\,d$, hence factor through the quotient |

Using any presentation for linear types, pairs of generators with variable-wise linearity relations for tensor types, and additional relations for quotients, every type in this table can be written in the form of Equation (6.5). This correspondence is a natural bijection with $\mathrm{Hom}_R(Q_b,N)$ for any value module $N$; for scalar quantities we take $N=R$.

**Specification of Laws** consists of a small family, each Law having a finite tuple of input types: designated subsets for set types, and the full linear input types above for module types. Both sides of a Law are scalar expressions built from coefficients in $k$, ring operations, and quantity applications, where the terms passed to quantities are built from primitive operations, designated sections, linear expressions, primitive set maps, and variables. All terms are assumed defined on the specified inputs, and the same input variable may occur repeatedly. A Law holds if both sides are equal on **all local inputs after any base change**. When only set types occur, this agrees with the fixed-input Laws of Chapter 5; when module types occur, the construction below using formal inputs expresses this semantics exactly.

**Construction of comparisons and residuals.**
We first construct the comparison map $h_Q:Q_b\to Q_{b'}$ induced by a structure isomorphism $h:b\to b'$. On $E_s$, $h$ acts by its component $h_s$; on a free set type, it acts via the orthogonal-idempotent representation $(a_{xy})$ of Theorem 4.3 as $e_x\mapsto\sum_y a_{xy}e_y$ (each row having finite support), which agrees with $e_x\mapsto e_{h(x)}$ on pieces given by set maps. It induces maps componentwise on direct sums and as $\bigotimes h_s$ on tensor types. From preservation of primitive operations, syntactic induction on linear expressions gives $h_{P_0}d_b=d_{b'}h_{P_1}$, inducing $h_Q:Q_b\to Q_{b'}$ on quotients. Since identities, composition, and inverses are preserved on basic types and by every constructor, the same laws hold for all types. Because these formulas are given by finite sums and products of coefficients and images of pure tensors, they commute with arbitrary base change.

Next we construct the residual ideal $I_b$. Set $A_b=\mathrm{Sym}_R Q_b$, and evaluate the native expressions using the universal quantity $Q_b\to A_b$. Choose a generating family $(g_{ia})_{a\in H_i}$ for each module input type $P_i$, and for every finite subset $F_i\subseteq H_i$ and independent variables $z_{ia}$, form

```math
v_i=\sum_{a\in F_i}z_{ia}g_{ia},\qquad
\rho_{\ell,\gamma,\boldsymbol F}(z)
 =t_\ell(q^{\mathrm{univ}},\gamma,\boldsymbol v)
  -t'_\ell(q^{\mathrm{univ}},\gamma,\boldsymbol v)\in A_b[z_{ia}]
```

(where $\gamma$ denotes the set-type inputs). Define $I_b\subseteq A_b$ to be the ideal generated by **all monomial coefficients** of these polynomials as $\ell,\gamma,\boldsymbol F$ vary. When there are no module inputs this reduces to the per-input residuals; for multilinear Laws it suffices to evaluate on tuples of generators; and for finite free types it agrees with the components in a basis. Because finite formal linear combinations of generators are used, this definition works verbatim for general non-free types as well.

Under the ring homomorphism $A_b\to R'$ determined by a candidate quantity model, the image of a residual agrees with the value of the native expression (by structural induction on quantity leaves and ring operations). If all monomial coefficients vanish, then the Law holds under every further base change and substitution of inputs. Conversely, if the Law holds universally, then evaluating at the formal inputs above over $R'[z_{ia}]$ makes the residual vanish, forcing all monomial coefficients to vanish. Since any element of an input module is locally a finite linear combination of generators, this is equivalent to the independently defined semantics of Laws.

Furthermore, let $\psi_h=\mathrm{Sym}(h_Q)$ be the algebra homomorphism on quantity coordinates induced by a structure isomorphism $h:b\to b'$. Translating inputs by $\gamma\mapsto h(\gamma)$ on set types and $v_i\mapsto h_{P_i}(v_i)$ on module types, preservation of primitive maps, the universal-quantity identity $\psi_h(q_b^{\mathrm{univ}}(x))=q_{b'}^{\mathrm{univ}}(h_Q x)$, and induction on ring operations yield

```math
\psi_h\bigl(\rho_{\ell,b}(\gamma,\boldsymbol v)\bigr)
 =\rho_{\ell,b'}\bigl(h(\gamma),(h_{P_i}v_i)_i\bigr)
```

Expanding each $h_{P_i}(g_{ia})$ as a finite linear combination of the target generators turns the right-hand side into a linear substitution of variables into the target universal-input polynomial. Each resulting coefficient is a finite linear combination of target residual coefficients, so $\psi_h(I_b)\subseteq I_{b'}$. The inverse isomorphism yields the reverse inclusion, and the same argument applies to changing generating families, so the ideal $I_b$ is independent of the choice of generating family. When a set-type comparison is given over a clopen partition, taking a common refinement of the clopen partitions for the finitely many inputs appearing in a Law, with orthogonal idempotents $u_a$ and piece-wise input images $\gamma_a$, expresses the residual as $\sum_a u_a\rho_{\ell,b'}(\gamma_a,\boldsymbol v')$. Because $u_a^2=u_a$ and $u_a u_c=0$ ($a\ne c$) eliminate mixed terms in polynomial products, the same ideal inclusion follows.

Let us verify the computation on concrete examples. For a linear quantity $q:R^2\to R$, the universal residual of the Law $q(v)^2=0$ is $t_1^2 z_1^2+2t_1 t_2 z_1 z_2+t_2^2 z_2^2$, so the cross term $2t_1 t_2$ is also among the generators. For rank $1$ with the Law $q(v)^2=q(v)$, taking the coefficients of $t^2 z^2-tz$ gives the generated ideal $(t)$. These differ from testing equations only on a basis over the base ring. Moreover, arbitrarily fixing the first coordinate of a frame by $t_1=1$ does not belong to the primitive syntax above; by contrast, declaring a designated section $c$ in the structure and imposing $q(c)=1$ is a legitimate Law, compared across structure isomorphisms via $h(c)=c'$.

With these preparations in place, we state the main theorem constructing the relative geometry of quantities and Laws over the base stack $\mathcal B_\sigma$.

**Theorem 6.10 (Relative geometry of quantities and Laws over the stack of structures).**
From the base of structures $\mathcal B_\sigma$, quantity types, and Law data of Definition 6.9, one can construct a quasi-coherent module $Q$ and a quasi-coherent algebra $\mathcal C$. Over the flat fppf site (whose objects are schemes flat and locally of finite presentation over $\mathcal B_\sigma$, with fppf covers), the residuals yield a quasi-coherent ideal $I\subseteq\mathrm{Sym}\,Q$ such that $\mathcal C=\mathrm{Sym}\,Q/I$. Writing $\iota_b$ for the pullback of this inclusion along any test morphism $b:T\to\mathcal B_\sigma$, we have

```math
I_b=\mathrm{im}(\iota_b:b^*I\longrightarrow\mathrm{Sym}_{\mathcal O_T}(b^*Q)),\qquad
b^*\mathcal C=\mathrm{Sym}_{\mathcal O_T}(b^*Q)/I_b
```

(injectivity of $\iota_b$ is not required for general $b$). Then the family of quantity-Law models over the structures is represented by the relative $\mathrm{Spec}$

**Equation (6.6)**

```math
\mathcal L=\mathrm{Spec}_{\mathcal B_\sigma}\mathcal C
 =\mathrm{Spec}_{\mathcal B_\sigma}(\mathrm{Sym}\,Q/I)
```

Its pullback along any test scheme $T$ and structure $b:T\to\mathcal B_\sigma$ is an affine $T$-scheme representing quantities of the native type satisfying all Laws over every $T'\to T$. Moreover, this construction is independent of the choice of cover and of generator-relation presentations, and requires no finiteness of the indexing sets of quantities, relations, or Laws.

**Construction and proof.**
First, we construct and descend the quasi-coherent module $Q$. On splitting affine charts, form the module $Q_b$ from the table via direct sums, tensor products, and cokernels. By the universal property for maps into any value module, $Q_b$ matches the quantity type, and the cokernel is uniquely isomorphic regardless of which generator-relation presentation is used. Direct sums, tensor products, and cokernels all commute with arbitrary base change (Lemma B.3), so $Q_b\otimes_R R'\cong Q_{b|R'}$ without invoking commutation of $\mathrm{Hom}$-modules with tensoring. The comparison isomorphisms $h_Q$ constructed above and their composition law give a descent datum on overlaps of charts, and since the overlap projections are fppf, module descent in Appendix B.3 descends $Q$.

Second, we construct the pullback $b^*Q$ along an arbitrary test morphism $b:T\to\mathcal B_\sigma$. The projection $X_T=X\times_{\mathcal B_\sigma}T\to T$ is an fppf cover of schemes; pulling back $Q$ and the comparison isomorphisms from the charts to $X_T$ and descending gives $b^*Q$. Comparison for two-step pullbacks descends from associativity of tensoring on $X_T$, yielding quasi-coherent modules on all test schemes compatible with base change. Independent quantities also form an fppf sheaf (for set types, gluing sections of $\mathcal O$ generator by generator; for linear and multilinear types, gluing maps via Lemma B.4). Annihilation of relations and satisfaction of Laws can likewise be checked faithfully flatly after any pullback, so $\mathrm{Hom}(b^*Q,\mathcal O_T)$ after descent agrees with the native quantity type.

Third, we construct the residual ideal $I$ and the quotient algebra $\mathcal C$. By the comparison formula proved above, the residual constructions on charts map to the same ideal on overlaps. For flat morphisms, the image ideal coincides with the tensor product of the ideal, so Appendix B.3 descends $I_b$ as a module and the inclusion as a module morphism $\iota$ to the flat fppf site. Over flat test morphisms, $\iota$ is injective and defines an ideal sheaf $I$. For a general test morphism $b:T\to\mathcal B_\sigma$, pull back the ideal module, inclusion map, and comparison isomorphisms from the atlas to $X_T=X\times_{\mathcal B_\sigma}T\to T$ as in the second step. Since the comparison isomorphisms still satisfy the cocycle condition after pullback, descending along this fppf cover constructs $b^*I$ and $\iota_b:b^*I\to\mathrm{Sym}(b^*Q)$. Injectivity is not required at this stage; we take the image $I_b=\mathrm{im}(\iota_b)$ of the descended map. Coherence of pullbacks and comparisons follows from associativity of tensoring on a common fppf refinement. By Lemma B.3, base change of the quotient algebra satisfies

```math
(\mathrm{Sym}_R Q_b/I_b)\otimes_R R'
 \cong\mathrm{Sym}_{R'}(Q_b\otimes_R R')/
       \mathrm{im}(I_b\otimes_R R'\longrightarrow\mathrm{Sym}_{R'}(Q_b\otimes_R R'))
```

This image is the ideal generated by the images of all monomial coefficients of the residuals, which coincides with the Law ideal after base change using the same universal inputs on the tensored generating family from Equation (6.5). Hence the quotient algebras are coherent for all test morphisms and define a quasi-coherent algebra $\mathcal C$ (we do not identify the family of image ideals with a family of modules preserving injectivity under arbitrary pullback).

Fourth, we verify the relative $\mathrm{Spec}$ and representability. By [Lemma B.7](../appendix-b-coefficients-and-descent/) and the relative $\mathrm{Spec}$ construction over stacks at the end of Appendix B.3, we form $\mathrm{Spec}_T(b^*\mathcal C)$, which together with the base-change isomorphisms yields Equation (6.6). Its sections over $T'\to T$ are algebra homomorphisms $\mathcal C_{b|T'}\to\mathcal O_{T'}$, which by the universal property of symmetric algebras and agreement of residual evaluation correspond bidirectionally to quantities of the native type satisfying all Laws. The two directions are locally mutually inverse, and hence globally mutually inverse by the sheaf condition for quantities. Morphisms incorporating structure isomorphisms consist of a structure isomorphism together with agreement of quantities under its comparison map; on the fiber over a fixed structure the structure isomorphism is fixed to the identity, recovering the set of quantity models.

Finally, we verify independence of choices. Two covers are compared on their common fppf refinement given by fiber product, and changes of presentation use the unique comparison isomorphism for $Q$ from its universal property for arbitrary value modules together with the generator-independence of the residual ideal. By full faithfulness of descent these comparison isomorphisms descend uniquely and compose coherently across three choices. □

A simple example illustrates why the image ideal is used under arbitrary base change. For a nonzero ring $k$, pulling back the ideal $I=(at)\subset k[a,t]$ over $k[a]$ to $a=0$ gives a nonzero module pullback $I\otimes_{k[a]} k$, yet the image of the induced map $I\otimes_{k[a]} k\to k[t]$ is zero. The Law ideal over $a=0$ is this image $0$, and the quotient algebra is $k[t]$.

Theorem 6.10 also subsumes the construction of Chapter 5 as a special case: taking a fixed set as the base structure, the fiber over $T=\mathrm{Spec}\,k$ is precisely Theorem 5.4 of Chapter 5. On the other hand, for a linear quantity on a finite locally free module $E$, we have $Q=E$, and points of the quantity space are linear functionals $E\to\mathcal O$. This is a different quantity type from the problem of choosing an arbitrary function $|E(R)|\to R$ afresh for each coefficient ring $R$: in the latter problem the input set itself varies with the coefficients, so whether it admits a tensor presentation of the form of Equation (6.5) must be investigated separately.

We summarize the scope of the scheme, quotient-stack, and relative-$\mathrm{Spec}$ presentations obtained so far, together with the research problems arising when extending to general realization schemes, in the following problem.

**Problem 6.11 (Representability conditions for general families of realizations).**
Given arbitrary small families of carriers and declarations and a primitive realization scheme $\sigma$ as in Definition 4.1, while retaining its coefficient semantic category, isomorphism groupoid, and quantity types, determine the following four points:

1. Describe from the primitive carriers a condition of finite frames or finite generators covering each realization, and when the locus where it holds is open, construct the actual transition maps on overlaps. Determine conditions under which markings eliminating automorphisms glue into a scheme, and conditions under which a smooth atlas and representable diagonal exist when automorphisms are present.
2. For families in Chapter 4 with varying support profiles, compare the colimit on affine test rings, its sheafification with respect to covers, and representability by schemes or algebraic stacks, and determine what locality of support is required to represent local families over arbitrary test schemes. Also extend locally split copying objects to an fppf stack, determining its objects, surjections, and representability conditions. Note that Zariski locally split objects are not closed under fppf descent: indeed, $\mathrm{Spec}\,\mathbb C\to\mathrm{Spec}\,\mathbb R$ is an fppf cover and $\mathbb C\otimes_{\mathbb R}\mathbb C\cong\mathbb C\times\mathbb C$ makes $\mathrm{Spec}\,\mathbb C$ a constant $2$-point realization over the cover, yet having no real points it is not isomorphic to the constant $2$-point realization over the single-point base $\mathrm{Spec}\,\mathbb R$.
3. For inverse systems adding declarations or Laws, determine conditions under which the affine inverse limit over the same finite frame recovers all objects and all morphisms of independent realizations. When the frame itself varies, construct a presentation by inverse limits or inductive limits (ind-presentation).
4. For each quantity type, determine whether one can construct a fixed-index generator-relation presentation whose base change is given by tensoring, and determine by which primitive formulas structure isomorphisms and Law inputs are compared. Apply Theorem 6.10 to quantities satisfying these conditions, and find presentations matching the model functors for other types.

For finite locally free tensor realizations with finitely many sorts, Theorems 6.5 and 6.7 solve (1), and for the quantities of Definition 6.9, Theorem 6.10 solves (4). When arbitrarily many quantities and Laws are added over the same fixed structure, the infinite-variable polynomial rings of Chapter 5 give an affine presentation, and for all morphisms between infinite carriers there is the presentation system by support profiles of Theorem 4.6. The goal of Problem 6.11 is to identify the representability conditions needed in general realization schemes while preserving the objects, morphisms, and base change of these individual constructions.

## 6.6 Intrinsic Generators from Input Words and Minimal Realizations

When reachability from named inputs generates the carriers, a generator marking is furnished by the primitive operations themselves. If dual observations also generate, the realization can be reconstructed up to isomorphism from finitely many published values. We construct the scheme presentation of the family satisfying this condition directly from quotient-module charts.
In this section we use in advance the finite-word-length generation condition from Setup 23.7 and Lemma 23.8 of Chapter 23. Those definitions and linear-algebraic proofs do not depend on Chapter 6 or Chapter 20. Reading Setup 23.7 and Lemma 23.8 in Section 23.4 first and then returning here allows one to follow the progression from generation conditions to moduli construction.

**Theorem 6.12 (Grassmannian presentation of minimal realizations).**
Fix the finite sorts, finite unary linear operations, inputs, observations, rank tuple, and linear Laws of [Setup 23.7](../ch23-finite-determination/). The open substack of realizations for which both the reachability map and the dual observation map are surjective is represented by a scheme $M_{\boldsymbol n}^{\min}$. This scheme can be constructed inside the Grassmannian scheme of quotients generated by input words by equations and open minor conditions. For any test scheme and any base change, pullback of the universal realization yields an equivalence of categories with the groupoid of minimal realizations.

**Construction and proof.**
Set $d=N-1$, and let $P_{s,r}$ be the free module of input words of length at most $r$ from Setup 23.7. First form the product

```math
G=\prod_{s\in S_0}\mathop{\mathrm{Gr}}\nolimits _{n_s}(P_{s,d+1})
```

where $\mathop{\mathrm{Gr}}\nolimits _{n_s}(P)$ classifies locally free quotients $\pi_s:P\twoheadrightarrow E_s$ of rank $n_s$. This is the construction of Construction 6.4 with no operations, forming matrix charts where $n_s$ generators form a basis and gluing via Equation (6.3); the proof of Theorem 6.5 gives its representability and universal quotient. If $n_s$ exceeds the rank of $P$, take the empty scheme; if $n_s=0$, take the unique zero quotient.

On $G$, let $G^\circ$ be the open subset where the restriction $\pi_{s,d}:P_{s,d}\to E_s$ to shorter words is already surjective. This open subset is cut out by maximal minors, and $K_{s,d}=\ker\pi_{s,d}$ is locally a direct summand. For each operation $e:s\to t$, form the named word-extension map

```math
\tau_e:P_{s,d}\longrightarrow P_{t,d+1},\qquad
[w,a]\longmapsto[ew,a]
```

and impose the equation $\pi_t\tau_e|_{K_{s,d}}=0$. Over this zero locus, there is a unique linear map $T_e:E_s\to E_t$ satisfying $T_e\pi_{s,d}=\pi_t\tau_e$. The inputs $i_s$ are already determined as the empty-word columns of $\pi_s$. By induction on word length, $\pi_s[w,a]=T_wi_u(a)$ for all columns with $|w|\le d+1$. Hence $\pi_s$ is precisely the reachability map generated from the reconstructed inputs and operations.

Over this zero-locus scheme, take the total space of the finite-rank vector bundle classifying all choices of observations $o_s:E_s\to\mathcal O^{q_s}$, and impose the closed condition that all residual components of the primitive Laws vanish. Let $M_{\boldsymbol n}^{\min}$ be the scheme obtained by further imposing the open condition that the dual observation rows of length at most $d$ generate $E_s^\vee$. Both the zero-map conditions and the Laws are component equations of finite matrices on each free chart; if the family of Laws is infinite, the same construction applies using the ideal generated by all their residuals. Surjectivity of reachability is built into the definition of $G^\circ$, and together with the observation condition it yields minimality in the sense of Lemma 23.8.

Conversely, from a minimal realization over a test scheme $T$, Lemma 23.8 yields surjectivity of reachability of length $d$, hence the canonical surjection $P_{s,d+1}\twoheadrightarrow E_s$ of length $d+1$. Its kernel defines a morphism $T\to G^\circ$. The actual operations satisfy $T_e\pi_{s,d}=\pi_t\tau_e$, so the morphism factors through the zero locus above, and also satisfies the observation and Law conditions, giving $T\to M_{\boldsymbol n}^{\min}$. Going back and forth recovers the same quotients, inputs, operations, and observations. Because any isomorphism preserves the canonical reachability surjections, it is unique, so two realizations corresponding to the same morphism are identified by that unique isomorphism. Thus, beyond merely eliminating automorphisms, we have genuinely represented both objects and isomorphisms over arbitrary test schemes.

Finally, since the short reachability surjections and their kernels split locally, the same kernel presentation is preserved under arbitrary pullback. Word extension, induced maps, observations, and Law residuals all commute with pullback. On overlaps of basis charts, the unique isomorphisms induced from the quotients provide the comparisons, whose composites agree on triple overlaps, so the universal realization and its arbitrary base changes glue. Openness of minimality follows from Lemma 23.8. □

This generator marking is determined by applying operation words to the images of the native inputs, and is not an auxiliary choice adjoined to the realization. Theorem 23.10 presents the same moduli via minors, shifts, and Law conditions on finite Hankel tables. Between the two presentations, computing published values from the reachability columns of the quotient and reconstructing the image submodule from published values are mutually inverse through unique isomorphisms. This yields intrinsic generators, concrete gluing, and base change of presentations for the finite unary linear realizations in Problem 6.11(1).

**Remark (Connection to spectral diagnostics).**
In a multilinear operation of Equation (6.1), fixing all arguments except one to sections generated from $0$-ary terms produces a unary linear map. Forming endomorphisms by type-compatible composition, sums, and scalar multiples of these and the primitive unary linear operations, their characteristic polynomials descend to the quotient forgetting frames. [Section D.5 of Appendix D](../appendix-d-finite-roots-and-stalks/) constructs root diagnostics from these primitive formulas, and Section D.6 gives conditions for selecting a single root from a finite étale family of roots.

[Part II](../) · [Notation](../notation/) ·
[Next chapter: Geometry of Semantics-Preserving Changes and Composition](../ch07-semantic-changes-and-composition/)
