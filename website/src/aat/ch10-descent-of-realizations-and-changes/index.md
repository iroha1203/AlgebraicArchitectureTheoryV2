---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 10: Descent of Realizations and Changes — AAT Monograph"
heading: "Chapter 10: Descent of Realizations and Changes"
eyebrow: "Part IV · Chapter 10"
abstract: "Proves effective descent of objects, morphisms and diagram completions for the specified declaration and coefficient covers. The two orders of gluing agree up to canonical isomorphism. The result extends to constrained changes under local admissibility and evaluation conditions."
description: "Effective descent of tensor, polynomial, and sheaf realizations, two-direction descent data and order commutation, diagram completions, and strict matching in AAT."
order: 112
llmsLabel: "AAT Ch. 10: Descent of Realizations and Changes"
sourcePath: "docs/aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md"
---

The existence of local candidates, the compatibility of those candidates on overlaps, and the reconstructibility of a global object with the original semantics from a compatible family of candidates are successively distinct conditions. In this chapter, we formulate these three stages as descent in both the direction of partitioning declarations and the direction of localizing coefficients. We reconstruct not only objects themselves, but simultaneously all semantics-preserving morphisms (not necessarily invertible) and all designated identifications (trivializations) on diagrams.

## 10.1 Descent in the Context and Coefficient Directions

We first formulate descent that reconstructs global realizations and morphisms from local realizations and morphisms for coverings of declaration contexts and coverings of coefficient spaces, respectively.

**Setting 10.1 (Primitive realizations and coverings).**
Declaration coverings are those of [Definition 3.3](../ch03-contexts-and-local-models/), chosen further so that for every Law (including its input sorts), every operation domain, every quantity, and every designated witness, the entire collection of its references is contained together in a single covering element. When handling changes that include theory interpretations, we assume that any covering element containing a declaration or Law also retains the support of the corresponding translation and derivation in [Construction 7.5](../ch07-semantic-changes-and-composition/).

In the coefficient direction, we use the following three realization modes and topologies:

1. **Tensor realizations of Chapter 4**: Carriers are quasi-coherent modules, with multilinear operations of finite arity, designated elements, and equalities of tensor expressions as primitive data. Coefficient coverings are Zariski or fppf coverings. When relations or partial operations are added, inclusions of quasi-coherent submodules and linear maps on their domains are taken as primitive data, using flat pullback. Laws in this case are restricted to those interpreted as equalities of tensor maps and inclusions of quasi-coherent submodules.
2. **Polynomial realizations of Chapter 7**: Finite locally free carriers of specified ranks, total polynomial operations with a finite degree bound $d_f$ uniform over the base for each operation $f$, polynomial Laws interpreted over all algebras, and linear state morphisms. Coefficient coverings are Zariski or fppf coverings. When descending framed charts, we pass back to finite locally free realizations forgetting the choice of bases.
3. **Sheaf realizations**: Carriers are sheaves of sets on the coefficient scheme, with sheaf morphisms, subsheaves representing relations, and subsheaves representing domains together with operations on them. As in Chapter 4, conjunctions of positive formulas are interpreted as intersections, disjunctions as joins of subsheaves, and existential quantifications as image subsheaves. Coefficient coverings are Zariski coverings. This mode does not require local constancy on each carrier.

In the third (sheaf) realization mode, pullback of each primitive map is the inverse image of sheaves, which preserves finite limits, sums, and images, and therefore preserves positive formulas and satisfaction of Laws. Preservation of relations means factoring through the submodule in the first (tensor) mode and through the subsheaf in the third (sheaf) mode. A morphism of partial operations is required to map designated domains into designated domains and commute on those domains. For problems with designated witnesses, declarations of witnesses are retained as well. Moreover, for native models on sets, coefficients are fixed and we use declaration restrictions that retain the entire carrier of each sort as in Chapter 3.

**Definition 10.2 (Descent category).**
Over a context covering $(U_i)$, an object consists of local realizations $A_i$ on each covering element together with a family of isomorphisms on double overlaps
$\theta_{ij}:A_j|_{U_i\cap U_j}\cong A_i|_{U_i\cap U_j}$
satisfying $\theta_{ii}=1$ and the cocycle condition $\theta_{ij}\theta_{jk}=\theta_{ik}$ on triple overlaps.
A morphism $h:(A_i,\theta^A)\to(B_i,\theta^B)$ is a family of structure-preserving morphisms $h_i:A_i\to B_i$ satisfying
$h_i\theta^A_{ij}=\theta^B_{ij}h_j$
on each double overlap.

For a coefficient covering $(T_a\to T)$, the same definition is used with intersections replaced by fiber products. We denote the resulting category of objects and morphisms by $\mathrm{Desc}$. Note that invertibility is not imposed on the morphisms $h_i$ themselves.

The following theorem guarantees that in all three realization modes of Setting 10.1, objects and all morphisms descend effectively in both the context and coefficient directions.

**Theorem 10.3 (Descent of objects and all morphisms).**
In the three modes of Setting 10.1, for both the context direction and the coefficient direction, the restriction functor
$\mathcal A(U,T)\to\mathrm{Desc}(\mathcal A)$
is an equivalence of categories. For native models as well, the same conclusion holds in the declaration direction. This reconstruction preserves the interpretation of primitive declarations, preserves and reflects satisfaction of all Laws, and recovers all morphisms (all $\mathrm{Hom}$-sets).

**Proof: Declaration direction.**
First, for each sort $s$, choose one index $i_s$ containing $s$ and set its carrier to be $X_s$. For any other index $i$ containing $s$, define the identification $\phi_{i,s}=\theta_{i_s i,s}$. By the cocycle condition on triple overlaps containing the same sort $s$, these satisfy
$\phi_{i,s}\theta_{ij,s}=\phi_{j,s}$.

Next, for each operation $f:(s_1,\ldots,s_m)\to t$, choose a covering element $U_i$ containing it and define

```math
f=\phi_{i,t}\,f_i\,(\phi_{i,s_1}^{-1},\ldots,\phi_{i,s_m}^{-1})
```

Since $\theta_{ij}$ preserves shared operations, the identity $\phi_{i,s}\theta_{ij,s}=\phi_{j,s}$ above ensures that this definition is independent of the choice of index $i$. Relations and domains are defined as the images of subobjects under the same isomorphisms $\phi_{i,s}$, and partial operations and quantities are defined by the same conjugation. Designated elements and witnesses are transported in the same way.

Because the entire support of each Law is contained in some covering element $U_i$, evaluating its formula agrees via the isomorphism $\phi_i$ with its evaluation in the local realization $A_i$. Witnesses of existential formulas are transported by the isomorphism, and in the sheaf realization case local witnesses are transported on the same open sets. Hence this construction preserves and reflects satisfaction of all Laws. The admissible class of carriers, linearity, and polynomial degrees are also invariant under transport by isomorphisms.

Finally, for a family of local morphisms $(h_i)$, define $h_s=\phi^B_{i,s}(h_i)_s(\phi^A_{i,s})^{-1}$ for each sort $s$. By the compatibility condition $h_i\theta^A_{ij}=\theta^B_{ij}h_j$, this is independent of $i$, and every structure-preservation equation can be checked on a context containing it. This construction and the restriction functor are mutually inverse on all morphisms. The round-trip natural isomorphisms on objects are given by $\phi_i$, and preservation of identities and composition follows from the componentwise formulas.

**Proof: Coefficient direction.**
We construct the reconstruction separately for each of the three realization modes.

1. **Tensor mode**: Using the equalizer of [Lemma B.4](../appendix-b-coefficients-and-descent/), descend each carrier and every linear map. By first forming descent data for finite tensor products, multilinear operations descend as linear maps from the corresponding tensor product to the output carrier. For submodule inclusions, descend the inclusion morphism itself and use faithful flatness to reflect injectivity. Operations on domains also descend by descent for all linear maps. Both sides of any preservation equation or Law agree after faithfully flat base change, hence agree over the original coefficients. A submodule Law $D_1\subseteq D_2\subseteq M$ is tested as whether the composite $D_1\to M/D_2$ is the zero map; flat pullback preserves this quotient and inclusion, and faithful flatness reflects vanishing of the composite. Moreover, finite local freeness, ranks, and designated elements descend by Lemma B.5.
2. **Polynomial mode**: Letting $E$ be the direct sum of the input carriers and $F$ the output carrier, a total polynomial operation of degree at most $d$ can be reconstructed as a section of the module
   $F\otimes\bigoplus_{j=0}^d\mathrm{Sym}^j(E^\vee)$.
   Over a local trivialization, reading monomial coefficients and evaluating polynomials are mutually inverse, and change of basis corresponds to linear substitution. Hence descending this finite locally free coefficient module together with a compatible section recovers the primitive operation. Laws and morphism preservation equations are equivalent to the vanishing of all residual coefficients at the universal input, so they are reflected by the same faithful flatness. This applies the construction of [Proposition 7.9](../ch07-semantic-changes-and-composition/) to each declaration.
3. **Sheaf mode**: Construct sections over an open set $O\subseteq T$ as families $x_a\in X_a(O\cap T_a)$ satisfying $\theta_{ab}(x_b)=x_a$ on overlaps. Because the uniqueness and gluing conditions on open coverings hold componentwise, this defines a sheaf. Relations and domains are constructed as the same compatible sections, and operations, quantities, and morphisms are defined by componentwise action. By induction from atomic formulas, these interpretations restrict on each $T_a$ to the original interpretations. Since inclusions of subsheaves can be checked locally, satisfaction of all Laws is reflected.

In all three modes, reconstruction from local morphisms is unique, and any morphism that is locally invertible has its inverse descend as well. □

The Zariski-locally split copying realizations introduced in Chapter 4 also satisfy coefficient-direction descent for Zariski coverings; extension to fppf coverings is the subject of Problem 6.11. This is because restricting the sheaf construction above to a splitting covering over each $T_a$ agrees with the native structure. On the other hand, to return to the object class of copying realizations in the declaration direction, one must verify the existence of an open covering on which the entire assembled structure splits simultaneously. For finite declarations and finite carriers, this is verified by taking a finite common refinement of open sets on which the finite tables of each map, relation, and domain are locally constant. Additional conditions for infinite presentations are addressed in Problem 10.11 at the end of this chapter.

## 10.2 Two-Direction Descent Data

When considering a context covering and a coefficient covering simultaneously, the cocycle conditions in each direction separately do not suffice to reconstruct a global object. A mixed condition requiring the identifications in the two directions to commute with each other is needed.

**Definition 10.4 (Double descent data).**
Given a context covering $(U_i)$ and a coefficient covering $(T_a\to T)$, specify an object $A_{ia}$ on each pair $(i,a)$, context-direction isomorphisms $\theta^a_{ij}$, and coefficient-direction isomorphisms $\eta^i_{ab}$. In addition to the cocycle conditions in each direction, impose the mixed square commutation equation on overlaps $(U_i\cap U_j,T_a\times_TT_b)$:

**Equation (10.1)**

```math
\theta^a_{ij}\eta^j_{ab}=\eta^i_{ab}\theta^b_{ij}
```

where canonical comparison morphisms for pullbacks are inserted into this equation as needed. A morphism of double descent data is a family of local structure-preserving morphisms commuting with the isomorphisms in both directions. The same commuting equations in both directions are also imposed on fixed trivializations.

The following simple example shows that the cocycle conditions in each direction alone do not guarantee Equation (10.1), causing no global object to exist.

**Example 10.5 (Mixed square).**
Place a two-point set on a sort shared by two contexts, and let two open sets of the coefficient space have nonempty intersection. Take the constant two-point sheaf as the carrier on each pair, and let the coefficient-direction isomorphisms be the identity. On the other hand, let the context isomorphism over the first open set be the identity, and over the second open set be the swap of the two points. Then each direction separately satisfies the cocycle condition by specifying the inverse isomorphism, yet Equation (10.1) on the intersection requires $1=\mathrm{swap}$, which fails. Hence there is no global object inducing all four specified identifications simultaneously.

## 10.3 Commutation of Globalization Order

When double descent data satisfies Equation (10.1), descending in the context direction first or in the coefficient direction first yields global objects that agree via a canonical and unique isomorphism.

**Theorem 10.6 (Two-direction descent and commutation of order).**
In the realization modes of Theorem 10.3, from double descent data one can construct both the object $A^{UC}$ obtained by descending contexts first and the object $A^{CU}$ obtained by descending coefficients first. Between these two objects there exists a unique isomorphism
$\Xi:A^{UC}\cong A^{CU}$
preserving the identifications with the local data, and $\Xi$ is natural in all local morphisms and fixed trivializations. Moreover, for finitely many directions, if Theorem 10.3 applies in each direction and the mixed conditions described below hold, then composites of comparison isomorphisms fixing the same data agree regardless of order.

**Construction and proof.**
Consider first descending coefficients before contexts. Equation (10.1) states that each $\theta_{ij}$ is a morphism of descent data in the coefficient direction. Hence one can construct the descended isomorphisms $\bar\theta_{ij}$ as restrictions to equalizers in the tensor and polynomial modes, or as actions on compatible sections in the sheaf mode. Their cocycle condition reduces over the coefficient covering to the original cocycle condition, and therefore holds by faithfulness of the reconstruction of all morphisms. Feeding these $\bar\theta_{ij}$ into the context-direction carrier selection and conjugation construction produces $A^{CU}$.

Conversely, when descending contexts first, transport the coefficient-direction isomorphisms $\eta_{ab}$ by componentwise conjugation in the context direction, and verify using Equation (10.1) that this is independent of the choice of context index. The cocycle condition is likewise checked componentwise, and subsequently applying the coefficient-direction equalizer or sheaf construction produces $A^{UC}$.

The two objects thus constructed come equipped with restriction identifications $\lambda^{UC}_{ia},\lambda^{CU}_{ia}$ on each $(i,a)$. Since the local isomorphisms $(\lambda^{CU}_{ia})^{-1}\lambda^{UC}_{ia}$ are compatible with the identifications in both the context and coefficient directions, applying the reconstruction of all morphisms in Theorem 10.3 twice produces a global morphism $\Xi:A^{UC}\to A^{CU}$. That $\Xi$ preserves primitive operations, domains, relations, and quantities can be checked via this local expression. Reconstructing the inverse local expression yields $\Xi^{-1}$, and faithfulness implies that both composites are identities.

Naturality with respect to morphisms and trivializations, as well as the composition law for comparison isomorphisms, also follow immediately because locally they reduce to comparing identities with identities. Note that this proof does not assume that equalizers commute with arbitrary functors in general; it uses only the reconstruction formulas for each primitive declaration and the uniqueness of morphism reconstruction. □

For finitely many directions, multi-direction descent data consists of objects on the finite product of index sets, overlap isomorphisms and cocycle conditions in each single direction, and the mixed square condition (Equation (10.1)) for every pair of distinct directions. Fix in advance the unit and associativity comparisons of pullbacks together with natural isomorphisms commuting pullbacks in distinct directions, assuming that the commutation isomorphisms commute with the unit and single-direction composition comparisons and that the two composites permuting three directions coincide. Under this coherence, the sides of each mixed square are compared on a common pullback. Upon descending one direction, the mixed square conditions ensure that the isomorphisms in the remaining directions also descend, and their cocycle conditions and mixed squares are preserved by faithfulness of morphism reconstruction. Hence, by induction on the number of directions, a reconstructed object is obtained for any order of descent. Between any two orders there is a unique comparison isomorphism preserving the identifications with all original local objects, and any two comparison composites linking three orders agree because they reduce locally to the same identity comparison. Therefore, regardless of how many times or in what order adjacent directions are swapped, the same comparison isomorphism is obtained.

## 10.4 Diagram Completions and Constrained Fibers

We now extend descent to the completions of fixed diagrams and constrained change families constructed in Chapter 8. To this end, we formalize what it means for admissibility rules and evaluation conditions to be local with respect to coverings.

**Definition 10.7 (Locality of conditions).**
Let an admissibility rule have the data $I,X_i,Q_i,P_r,\Delta_r,F_r,\mathcal B_H$ of Definition 8.1. Its semantic conditions are said to be **local** with respect to coverings if records and all comparison morphisms satisfy effective descent, membership in the admissible subsets is preserved by restriction, and membership is reflected upon reconstructing compatible records. On the evaluation side as well, we specify a groupoid $E$ of records and all comparison morphisms, an evaluation functor commuting with restriction, and an isomorphism-invariant full subgroupoid $V\subseteq E$, and require the same properties.

In the following concrete class, this locality can be proved directly from primitive declarations:

- Types are record types for carriers, primitive maps, identifications, parameters, and chosen witnesses, with $X_i,P_r$ being their concrete data.
- Conditions $Q_i,\Delta_r$ are defined by equations involving fixed operations or fixed domains, polynomial preservation equations, unit conditions, or commuting equations of designated maps.
- Generation rules $F_r$ are composition, substitution, and evaluation of these records.
- Comparison morphisms are structural isomorphisms on all components that transport fixed data and witnesses; generators of comparisons are also taken from these component isomorphisms, with relations specified as their equations.
- Each declaration covering covers not only the condition formulas, but all references of records, witnesses, and comparisons.
- $E$ and $V$ on the evaluation side are constructed from the same kinds of records and primitive conditions.

Note that this specification directly stipulates the conditions that semantic records must satisfy, rather than taking syntactic generability of candidates as the admissibility condition.

Locality of each condition in this class is verified as follows. Locality of equations follows from Theorem 10.3, and being a unit ($g$ being a unit) is tested via the vanishing of the quotient ring $R/(g)$ and faithful flatness. For chosen transports or factorizations, descend the map together with its commuting equations. Injectivity, surjectivity, and isomorphism conditions are also reflected under faithfully flat base change (faithfully flat local) via kernels and cokernels.

However, Definition 8.1 also requires conditions to be preserved under all allowed coefficient changes. While surjectivity and isomorphism are preserved under arbitrary coefficient change, injectivity is not preserved in general (for example, $2:\mathbb Z\to\mathbb Z$ is injective, but ceases to be injective after base change to $\mathbb F_2$). When using an injectivity condition, one either restricts coefficient morphisms to flat morphisms or specifies the condition of remaining injective after every coefficient change. The latter is stable under coefficient change by definition, and if it holds locally, it can be reflected after any base change using faithful flatness. Also, for injections equipped with a designated left inverse, including that left inverse in the record allows use under arbitrary coefficient change. On the other hand, for general existential conditions, the existence of local witnesses alone does not necessarily yield a global witness.

**Theorem 10.8 (Descent of all completions and constrained changes).**
Use the realization modes of Theorem 10.3. Specify a small category $J$, a fixed subcategory $K_{\mathrm{fix}}$, a fixed diagram $d$, and an endpoint $a$ together with its restrictions, assuming the evaluation map is compatible with restriction. For $H,V$ consisting of records, comparisons, and primitive conditions as in Definition 10.7, or for $H,V$ whose locality in the sense of Definition 10.7 has been proved separately, the groupoid $\mathcal D_{J,K_{\mathrm{fix}},d}$ of all completions and the constrained change family $\mathcal F^{\partial}_{a,H,V}$ of Chapter 8 satisfy descent for objects and all comparison morphisms. Moreover, this reconstruction and the order-commutation isomorphism of Theorem 10.6 preserve fixed trivializations.

**Proof.**
We first prove the claim for diagram completions $\mathcal D_{J,K_{\mathrm{fix}},d}$. Reconstruct each vertex of the local diagrams by object descent in Theorem 10.3 and each edge by descent of all morphisms. Since identity and composition equations hold after reconstruction by faithfulness of morphism reconstruction, we obtain an actual functor $D:J\to\mathcal A$. Descending the isomorphisms $\alpha$ on the fixed subcategory together with their inverses descends naturality and both inverse equations as well, yielding a trivialization $\alpha:D|_{K_{\mathrm{fix}}}\cong d$. Comparison morphisms $\beta$ are reconstructed in the same way, and the compatibility equation $\alpha'\beta|_{K_{\mathrm{fix}}}=\alpha$ on the fixed part is checked locally.

Next, we prove the claim for the constrained change family $\mathcal F^{\partial}_{a,H,V}$. Descend the witnesses of admissible records and their comparison morphisms by the same reconstruction of primitive declarations, and reflect each condition $Q_i$ from local to global to obtain $c\in\mathcal C_H$. Then descend the endpoint identification $\alpha:\partial c\cong a$. This yields an object in the domain of the evaluation functor; by naturality of the evaluation functor, local evaluations agree with the restrictions of the global evaluation. Finally, reflecting membership in the subgroupoid $V$ from local to global gives an object of Equation (8.1). Comparison morphisms and their fixation conditions are reconstructed as the same commuting equations.

Because all of these constructions consist solely of reconstructing primitive declarations, they also commute naturally with the order-commutation isomorphism of Theorem 10.6. □

## 10.5 Matching and Globalization

So far we have treated general descent allowing isomorphisms on overlaps, but in many situations one uses strict equality on overlaps (strict matching) while preserving references to observations. We conclude by clarifying its role and limitations.

**Example 10.9 (Retaining references to observations).**
Fix two variables $X,Y$ over an additive group $A$ and the observation $T=X+Y$. Taking state carrier $A^2$, observation map $o(x,y)=x+y$, and changes $h_{a,b}(x,y)=(x+a,y+b)$, the observation-preservation condition $oh_{a,b}=o$ is equivalent to $a+b=0$. Thus observation-preserving corrections are precisely those of the form $(a,-a)$.

If one instead splits the context into $\{X\}$ and $\{Y\}$ without retaining the observation formula and fixes each individual variable as an observation on its own side, each local correction is forced to be $0$. However, this restriction is not the correct restriction of the original fixed observation. Only by including $X,Y$ and addition together in a context containing the observation declaration can the preservation condition $h_X+h_Y=0$ be restricted and reconstructed as the same equation.

**Proposition 10.10 (Strict matching).**
In the native models of Chapter 2 with fixed coefficients, fix the realizations of declarations and operations and the components of comparison morphisms, and take data in which both objects and morphisms are strictly equal on overlaps. When local fixation conditions can be tested declaration by declaration, their amalgamation yields a unique global object and global morphism.

**Proof.**
Extract the interpretation of each declaration and each component of a morphism directly from a context containing it. Compatibility by equality on overlaps ensures independence from the choice of context, and Laws and fixation conditions can be checked on contexts containing their entire supports. Since every declaration is covered by some covering element, the resulting global object and morphism are unique. □

In Chapter 11, where designated operations are strictly fixed, this proposition is also applied to zero conditions on forbidden candidates. Whether strict equality on overlaps can be replaced by identification via arbitrary isomorphisms depends on whether those isomorphisms can be extended globally while preserving the fixation conditions. [Example 11.15](../ch11-ariadne-relative-repairs/) computes the difference between the two concretely.

**Problem 10.11 (Realization classes and locality of general rules).**
For an arbitrary realization mode $\sigma$, determine the effectiveness of descent from its interpretations of carriers, domains, and Laws. In particular, for locally split copying realizations with infinite presentations, find conditions ensuring that the entire structure assembled in the declaration direction splits simultaneously over a single open covering. For general $H,V$, separate descent of chosen witnesses from local existential conditions, and prove the locality of Theorem 10.8 from primitive rules. Note that the problem of transporting two-direction comparisons to arbitrary readings and ensuring coherence with composition of readings is deferred to Chapter 14.

[Table of Contents](../) · [Notation](../notation/) · [Next Chapter](../ch11-ariadne-relative-repairs/)
