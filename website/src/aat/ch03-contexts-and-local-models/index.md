---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 3: Contexts and Local Models — AAT Monograph"
heading: "Chapter 3: Contexts and Local Models"
eyebrow: "Part I · Chapter 3"
abstract: "Defines dependency-closed declaration contexts and Law supports, proves strict assembly of models and morphisms over declaration covers (including marked locally free modules), distinguishes declaration fragments from finite value fragments, and compares declaration restriction with geometric localization."
description: "Chapter 3 of the SHIGURE monograph on Algebraic Architecture Theory: declaration contexts, local models, strict gluing over covers, finite value fragments, and comparison with Zariski localization."
order: 105
llmsLabel: "AAT Ch. 3: Contexts and Local Models (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md"
---

Specifying what is extracted locally from an object determines both the direction of restriction and the conditions for global assembly. In this chapter we first define a *declaration context*, which extracts a subset of declarations from a raw presentation. Under this restriction, the carrier of each retained sort is kept in full while operations and Laws are selected together with their inputs and references. After proving strict assembly of objects and morphisms along declaration covers, we draw a sharp distinction between this locality, *finite fragments of values* reading only finitely many states or queries, and geometric localization to open subsets of coefficient spaces.

## 3.1 Dependency-Closed Contexts and Supports of Laws

To carve out a meaningful subtheory from part of a raw presentation, one must include without omission every sort, symbol, and derivation basis referenced by the retained operations and Laws. In this section we define declaration contexts and supports as this dependency closure.

**Definition 3.1 (Declaration Context).**
Let $\mathrm{Decl}(\mathcal P)$ denote the set of all declarations contained in a raw presentation $\mathcal P$, including sorts, operations, relations, partial operations, quantities, and named Law declarations. A partial operation together with its domain and graph symbols is treated as a single declaration unit. **Dependency** between declarations is defined by the following reference relations:

- Every operation, relation, and quantity depends on all of its input sorts and output sort.
- Every partial operation depends on its input sorts and output sort; if its domain is represented by another sort and inclusion operations, it also retains that sort and those inclusion operations.
- Every Law depends on all sorts appearing in its variable context, all symbols appearing in its input formula $\iota_\ell$ and conclusion formula $\chi_\ell$, and the dependencies of those symbols, including the sorts of all variables bound by $\exists$ and $\mathrm{let}$.
- A derived Law declaration further depends on all sequents appearing in its attached finite derivation tree, their typed variable contexts, the declarations occurring in the structural axioms for graphs used, and the mandatory Laws used. The sorts of all free and bound variables in each formula are retained, and closure under dependency is required for all those declarations as well.

A **declaration context** $U$ is a subset of $\mathrm{Decl}(\mathcal P)$ closed under the dependency relation above.

For a term $t$ or positive formula $\varphi$ over a fixed variable context, its **support** $\mathrm{Supp}(t)$ or $\mathrm{Supp}(\varphi)$ is defined as the dependency closure of all sorts in its variable context, all primitive symbols appearing in its syntax tree, and the sorts of all bound variables. Sorts in the variable context are included even if the corresponding variable does not actually occur in the formula. Likewise, the smallest dependency closure of declarations needed to read the formulas and inputs of a Law $\ell$ is called $\mathrm{Supp}(\ell)$. When a context must also retain the Law declaration itself, one takes the dependency closure of $\{\ell\}\cup\mathrm{Supp}(\ell)$. Note that supports contain declarations needed to interpret sorts and formulas, not concrete input values.

We write $\mathrm{Ctx}(\mathcal P)$ for the category of declaration contexts with inclusions $V\subseteq U$ as unique morphisms $V\to U$. Because arbitrary intersections and arbitrary unions of dependency-closed sets are again dependency-closed, both yield declaration contexts. For a context $U$, the **restricted presentation** $\mathcal P|_U$ retains only the declarations and Laws in $U$, with mandatory Laws given by the mandatory Law declarations belonging to $U$. Derivation trees attached to derived Laws are retained verbatim: since every declaration and axiom occurring in the derivation tree lies in $U$ by dependency closure, the same tree remains a valid derivation in the restricted language.

For example, consider deriving $\top\vdash_{\varnothing}\exists x:S\,\top$ from the totality of a constant $c:S$. Although $c$ does not appear in the conclusion formula itself, its derivation uses the structural graph axiom for $c$. Consequently, any context retaining this derived Law must also contain the declaration of $c$, preserving inside the restricted presentation the witnessing data that entailed nonemptiness of the carrier. Even for a mandatory Law with the same existential conclusion, the sort $S$ of the bound variable belongs to its support.

Observe carefully that retaining a sort $s$ in a context does not slice out a subset of states from the carrier $X_s(A)$. Under declaration restriction, the entire carrier $X_s(A)$ of every retained sort is preserved intact. For instance, in a context containing an operation $f$, the values of $f_A$ at every input are retained in full.

## 3.2 Restriction of Models, Morphisms, and Evaluations

Along an inclusion of declaration contexts $V\subseteq U$, models and morphisms restrict to $V$ by forgetting all declarations in $U\setminus V$. In this section we show that this restriction preserves evaluation of all terms, formulas, and Laws whose support lies in $V$, and defines a contravariant functor.

**Proposition 3.2 (Restriction and Evaluation).**
Let $V\subseteq U$ be an inclusion of declaration contexts, and let $A$ be any structure of the signature of $\mathcal P|_U$. For any term, positive formula, or Law whose support is contained in $V$, its domain, evaluation, and satisfaction in the structure $A|_V$ obtained by forgetting declarations in $U\setminus V$ coincide with those in the original structure $A$.

Assigning to each declaration context $U$ its model category $\mathcal A(U):=\mathcal A_{\mathbb T_{\mathcal P|_U}}$ yields, for each inclusion $V\subseteq U$, a forgetful restriction functor

**Equation (3.1)**

```math
\mathrm{res}_{U,V}:\mathcal A(U)\longrightarrow\mathcal A(V),
\qquad A\longmapsto A|_V,
```

which strictly respects identities and composition.

**Proof.**
Define $A|_V$ by extracting unchanged from $A$ the carriers, operations, relations, domains, and quantities for declarations retained in $V$. By dependency closure of $V$, all input/output sorts of retained operations and all input sorts of retained Laws lie in $V$, so this forms a structure of $\mathcal P|_V$.

First, induct on the syntax tree of any term $t$ with support in $V$. Because retained primitive operations are identical maps in $A$ and $A|_V$, domains and evaluated values agree on operation applications. For binding expressions, evaluate the first term to the same value and apply the induction hypothesis to the body under the extended assignment.

Next, induct on positive formulas with support in $V$ from atomic formulas through conjunction, disjunction, and existential quantification. Every sort quantified existentially lies in $V$, and its entire carrier is retained intact, so witnesses range over the exact same set on both sides. Hence satisfaction of positive formulas agrees. Applying this agreement to the input and conclusion formulas of a Law shows that Law satisfaction agrees as well. Everything up to this point holds for arbitrary structures $A$.

Now suppose $A\in\mathcal A(U)$ is a model. Any mandatory Law $\ell$ in $V$ has its entire support contained in $V$ by dependency closure; since $A\models\ell$, the preceding result gives $A|_V\models\ell$. Thus restriction sends models to models.

On morphisms, restriction extracts the component maps on sorts retained in $V$. The structure-preserving conditions for retained declarations are verbatim the original conditions and therefore hold. Identities and composition match componentwise, and two-step restriction $(A|_V)|_W$ extracts the exact same data as one-step restriction $A|_W$, giving strict equality. $\square$

Hence $\mathcal A$ is a category-valued functor on $\mathrm{Ctx}(\mathcal P)^{\mathrm{op}}$. Declaration restriction preserving formula supports keeps syntactic restriction and semantic evaluation aligned simultaneously; if one were to retain only the conclusion of a Law while forgetting its input formula, the agreement of input sets in the proof above would break down.

## 3.3 Covers and Locally Compatible Data

In this section we introduce *declaration covers* covering a declaration context by smaller contexts, and prove that local models and local morphisms agreeing strictly on overlaps assemble uniquely into global models and global morphisms. As an application, we establish declaration-direction assembly for marked finite locally free modules.

**Definition 3.3 (Declaration Cover and Strictly Compatible Family).**
A **declaration cover** of a declaration context $U$ is a family of contexts $(U_i\subseteq U)_{i\in I}$ indexed by a small set $I$ such that $\bigcup_{i\in I}U_i=U$. Because each $U_i$ is dependency-closed, in particular every Law declaration in $U$ together with its entire support is contained in at least one $U_i$. The identity inclusion is a cover, pullback to $V\subseteq U$ yields $(U_i\cap V)_{i\in I}$, and refining each $U_i$ by a cover again yields a cover of $U$. These properties follow directly from the laws of union and intersection and define the covering rules on declaration contexts.

A **strictly compatible family** of local models $A_i\in\mathcal A(U_i)$ is a family $(A_i)_{i\in I}$ satisfying, for all $i,j\in I$,

**Equation (3.2)**

```math
A_i|_{U_i\cap U_j}=A_j|_{U_i\cap U_j}.
```

This equality means agreement of all data—carriers of shared sorts, operations, relations, domains, and quantities. A **compatible local morphism** between two compatible families $(A_i),(B_i)$ is a family of local morphisms $(h_i:A_i\to B_i)_{i\in I}$ satisfying $h_i|_{U_i\cap U_j}=h_j|_{U_i\cap U_j}$ for all $i,j\in I$. We write $\mathrm{Match}((U_i),\mathcal A)$ for the category of strictly compatible families and compatible local morphisms.

Note that in descent data identifying local objects via isomorphisms rather than equalities, one specifies additional isomorphisms $\theta_{ij}:A_j|_{U_i\cap U_j}\xrightarrow{\sim}A_i|_{U_i\cap U_j}$ satisfying cocycle conditions $\theta_{ii}=\mathrm{id}$ and $\theta_{ij}\theta_{jk}=\theta_{ik}$ on triple overlaps, together with morphism compatibility $h_i\theta^A_{ij}=\theta^B_{ij}h_j$. The following two theorems treat the strictly compatible case where $\theta_{ij}=\mathrm{id}$ and Equation (3.2) holds.

**Theorem 3.4 (Strict Assembly over a Declaration Cover).**
For any small raw presentation, declaration context $U$, declaration cover $(U_i)_{i\in I}$, and strictly compatible family of local models $(A_i)_{i\in I}$, there exists a unique global model $A\in\mathcal A(U)$ satisfying $A|_{U_i}=A_i$ for all $i\in I$.

**Construction and Proof.**
**1. Construction of carriers.**
For each sort $s\in U$, choose an index $i$ with $s\in U_i$ by the covering condition, and set $X_s(A):=X_s(A_i)$. If another index $j$ also satisfies $s\in U_j$, then $s\in U_i\cap U_j$, so Equation (3.2) gives $X_s(A_i)=X_s(A_j)$. Hence $X_s(A)$ is uniquely determined independently of $i$.

**2. Construction of operations, relations, domains, and quantities.**
For an operation $f\in U$, choose a context $U_i$ containing $f$. By dependency closure, all input and output sorts of $f$ also lie in $U_i$, and their carriers equal the global carriers just defined, so we may set $f_A:=f_{A_i}$. If another $U_j$ also contains $f$, equality on $U_i\cap U_j$ (Equation (3.2)) yields the exact same map. Relations, domains and partial maps of partial operations, and quantities are defined in the exact same way. This construction is the union of local data uniquely determined per declaration; it does not assume existence of a global model beforehand.

**3. Satisfaction of mandatory Laws and agreement of restrictions.**
Take any mandatory Law $\ell$ in $U$. By the covering condition, $\ell\in U_i$ for some $i$, and by dependency closure $U_i$ contains all input sorts and the entire support of $\ell$. For any input $\gamma\in I_\ell^A$, agreement of evaluation in Proposition 3.2 gives $\gamma\in I_\ell^{A_i}$. Because $A_i$ satisfies $\ell$, the conclusion formula holds in $A_i$, and by Proposition 3.2 again it holds in $A$. Hence $A$ satisfies all mandatory Laws of $U$, and by construction $A|_{U_i}=A_i$ for every $i$.

**4. Uniqueness.**
Suppose another global model $A'\in\mathcal A(U)$ satisfies $A'|_{U_i}=A_i$ for all $i$. Every declaration belongs to at least one $U_i$, so its interpretation agrees in $A'$ and $A$. Since all declarations are covered, all carriers, maps, and relations coincide, giving $A'=A$. $\square$

Not only objects, but also structure-preserving morphisms assemble uniquely from local data:

**Theorem 3.5 (Local Assembly of Structure-Preserving Morphisms).**
For the same declaration cover $(U_i)_{i\in I}$ and two global models $A,B\in\mathcal A(U)$, any compatible local morphism $(h_i:A|_{U_i}\to B|_{U_i})_{i\in I}$ uniquely assembles into a global structure-preserving morphism $h:A\to B$ satisfying $h|_{U_i}=h_i$ for all $i$. This construction commutes with restriction, identities, and composition. Therefore, the restriction functor yields an isomorphism of categories

**Equation (3.3)**

```math
\mathcal A(U)\ \cong\ \mathrm{Match}((U_i),\mathcal A).
```

**Proof.**
For each sort $s\in U$, choose $U_i$ containing $s$ and set $h_s:=(h_i)_s$. Compatibility $h_i|_{U_i\cap U_j}=h_j|_{U_i\cap U_j}$ ensures $h_s$ is independent of the choice of $i$.

To verify the structure-preserving conditions, take any operation $f\in U$ and choose $U_i$ containing $f$. By dependency closure, $U_i$ contains all input and output sorts of $f$, whose component maps coincide with $h_s$, so the preservation equation for $h_i$ is verbatim the preservation equation for $h$. Preservation of relations and domains, and commutativity with partial operations and quantities, are checked identically. When observations are included as declarations, observation commutativity is likewise checked in a context containing the observation declaration.

Because all sorts are covered, the morphism restricting to each $h_i$ is unique. Assembling local identities yields the identity, assembling local composites yields componentwise composition, and restricting to another context before assembling extracts the same component maps, so assembly commutes with restriction. Combining this with Theorem 3.4 gives the inverse functor for Equation (3.3). $\square$

The condition that a cover must cover Law declarations themselves—not merely operations—is essential. For example, consider a presentation on a single two-point carrier with two operations $f,g$ and the Law $g(f(x))=x$. Taking one context containing only $f$ and another containing only $g$, and assigning the constant $0$ map to each, the shared sort carrier agrees; yet the global composite $g\circ f$ is constant $0$, violating $g(f(x))=x$ at $x=1$. Although these two contexts cover all operations, neither contains the Law declaration and its support, so they do not form a declaration cover.

### Application to Modules with Generators

As an important application of Theorem 3.4, we show that realizations by marked finite locally free modules over a fixed coefficient ring $R$ also assemble strictly along declaration covers.

**Proposition 3.6 (Declaration-Direction Assembly of Finite Locally Free Realizations).**
Fix a commutative ring $R$ together with a finite number of generators $m_s$ and rank $n_s$ for each sort $s$. Suppose the presentation consists of the ring sort $R$ and its ring operations, a module sort for each type with module operations, scalar action, and $m_s$ named generators, together with finite-arity $R$-multilinear operations and Laws. Suppose that any context containing a sort $s$ simultaneously retains its module operations, scalar action, named generators, $m_s,n_s$, and all declarations of $R$, and is closed under dependencies of operations and Laws.

A **marked realization** over a context $V$ consists of data for each $s\in V$,

**Equation (3.4)**

```math
K_s\subseteq R^{m_s},\qquad
Q_s=R^{m_s}/K_s,\qquad
\pi_s:R^{m_s}\twoheadrightarrow Q_s,
```

together with interpretations of all multilinear operations in $V$ satisfying all mandatory Laws in $V$. Here $K_s$ is a submodule, $Q_s$ is a finite locally free module of rank $n_s$, and the named generators are the images under $\pi_s$ of the standard basis of $R^{m_s}$ (finite local freeness and the rank specification are conditions imposed on the per-sort data, not additional positive Laws).

Given a declaration cover $(U_i)$ of a context $U$ and a marked realization on each $U_i$ with the coefficient ring fixed to the same $R$ throughout, if the submodules $K_s$ of shared sorts and all shared operations agree on every overlap $U_i\cap U_j$, then there exists a unique marked realization on $U$ restricting to the given local realizations on each $U_i$.

**Proof.**
Take the fixed data $M_0$ of Definition 2.2 to be the coefficient ring $R$ and work in the semantic category of the declarations above. Each multilinear operation is interpreted as a multi-argument set map, with multilinearity imposed as equational Laws in each variable (matching linear maps out of tensor products by the universal property). By hypothesis, the entire bundle of declarations attached to each sort is retained together in every context.

Whenever the kernels $K_s$ agree for a shared sort $s$ on an overlap, the canonical quotient set $Q_s=R^{m_s}/K_s$, its module structure, and its named generators defined by Equation (3.4) coincide strictly. Since shared operations also agree by hypothesis, the given family of local realizations satisfies the strict compatibility condition of Theorem 3.4. Hence Theorem 3.4 uniquely assembles a global model whose quotient for each sort is the exact same $R^{m_s}/K_s$ chosen locally; therefore the surjections $\pi_s$, finite local freeness, and prescribed ranks $n_s$ are all preserved. Multilinearity of every operation and satisfaction of every Law hold in a context $U_i$ containing them. Uniqueness follows because each $K_s$ and each operation is determined by its restrictions. $\square$

Note that in this proposition only the declarations are covered while the coefficient ring $R$ stays fixed globally. Geometric descent of modules along open covers of coefficient spaces connects to [Chapter 6](../ch06-families-and-moduli/).

The following example concretely illustrates how assembly succeeds when the shared kernel $K_q$ matches and fails to preserve the named generators when the kernels differ.

**Example 3.7 (Matching vs. Mismatching Shared Kernels).**
Take $R=\mathbb Q$ and three sorts $p,q,r$ of rank $1$ with generator counts $1,2,1$. Give the shared sort $q$ the presentation

**Equation (3.5)**

```math
K_q=\mathbb Q(3,-2),\qquad
Q_q=\mathbb Q^2/K_q,\qquad
\phi:Q_q\xrightarrow{\sim}\mathbb Q,\quad
[x,y]\longmapsto 2x+3y.
```

The kernel $K_q$ is the displayed one-dimensional subspace, and $\phi([1/2,0])=1$, so $\phi$ is an isomorphism. Setting $e:=[1/2,0]$, the two named generators are $[1,0]=2e$ and $[0,1]=3e$.

In the left context, place sorts $p,q$ and operations $f:\mathbb Q\to Q_q$, $g:Q_q\to\mathbb Q$ defined by $f(a)=2ae$ and $g(z)=\phi(z)/2$. In the right context, place sorts $q,r$ and operations $u:Q_q\to\mathbb Q$, $v:\mathbb Q\to Q_q$ defined by $u(z)=3\phi(z)$ and $v(a)=(a/3)e$. Impose the two round-trip identity Laws in each context. Direct computation gives $gf(a)=a$, $fg(z)=\phi(z)e=z$, $uv(a)=a$, and $vu(z)=z$, so all Laws hold. Because the kernel and generators of the shared sort $q$ agree on both sides, Proposition 3.6 assembles them into a single global marked realization.

By contrast, alter the right side alone to $K'_q=\mathbb Q(0,1)$, $Q'_q=\mathbb Q^2/K'_q$, $\phi'([x,y])=x$, $e':=[1,0]\in Q'_q$, $u'(z)=3\phi'(z)$, and $v'(a)=(a/3)e'$. Here again $u'v'(a)=a$ and $v'u'(z)=\phi'(z)e'=z$, so the right-hand round-trip Laws hold. Yet no isomorphism $F:Q_q\to Q'_q$ can preserve the shared named generators: any such $F$ would satisfy $F\pi_q=\pi'_q$, whence injectivity of $F$ would force $\ker\pi_q=\ker\pi'_q$, contradicting $K_q\ne K'_q$ in Equation (3.5). Thus these two local realizations cannot assemble into a single global realization preserving the same named generators.

## 3.4 Finite Fragments

Distinct from the *declaration restriction* treated above are *finite fragments of values* obtained from finitely many state samples and finitely many queries. In this section we separate these two kinds of finite restriction and formulate the problem of recovering global models and morphisms from finite value fragments.

**Definition 3.8 (Two Kinds of Finite Restriction).**
1. A **finite declaration fragment** is a finite dependency-closed subset $F$ of a declaration context $U$, together with its restricted presentation $\mathcal P|_F$. Restricting a model to $F$ retains the entire carriers of the kept sorts and the values of the kept operations at all inputs.
2. A **finite value fragment** is finite data obtained by specifying finitely many sample names per sort, the states they denote, and the outcomes of finitely many queries—such as values of operations at specified inputs, membership in graphs, relations, or domains, and values of quantities. The query schema specifies value types, kinds of atomic facts queried, whether both true and false outcomes are recorded, and how outputs outside the sample set are recorded. The map forgetting everything from a model except this finite data is restriction to a value fragment.

For instance, a local model retaining the declaration of an operation $f:X\to X$ holds $f(x)$ for every $x\in X$. By contrast, a finite value fragment querying whether $f(a)=b$ on a finite set $Q\subseteq X\times X$ holds answers only for those finitely many pairs; for unqueried pairs, no answer exists in the fragment.

When a family of finite declaration fragments covers $U$, Theorems 3.4 and 3.5 apply immediately. If every declaration belongs to a finite dependency-closed subset, then all finite dependency-closed subsets form a directed cover closed under finite unions, and a strictly compatible family over it uniquely recovers the global model and morphisms with all carriers and all operations. In presentations built from basic signatures and finite-formula Laws, the dependency closure of every declaration is finite, so this condition holds automatically. When an extra specification forces infinitely many declarations per sort to be retained together, the finite-closure condition must be checked separately for that specification.

By contrast, whether a compatible family of finite value fragments fully recovers global models and morphisms is nontrivial, leading to the following problem:

**Problem 3.9 (Complete Description by Finite Value Fragments).**
For a small theory $\mathbb T$, give a finite restriction scheme specifying state samples, queries, admissible finite values, and their preserving maps from primitive data. Let the index set of finite fragments be a directed set $I$, and construct for each $i\in I$ a category $\mathcal F_i$ of local data and preserving maps, forgetful functors $r_{ji}:\mathcal F_j\to\mathcal F_i$ for $i\le j$, and restriction functors $r_i:\mathcal A_{\mathbb T}\to\mathcal F_i$ from global models, satisfying unit/composition laws for $r_{ji}$ and compatibility $r_{ji}r_j=r_i$. Define each category $\mathcal F_i$ from the consistency conditions of its finite schema, independently of global realizability. Include all locally consistent data, even when their global realizability is unknown.

Under this setting, find conditions—in terms of operation arities, query coverage, output witnesses, and carrier/support conditions—under which both of the following hold:

1. For every strictly compatible family $(F_i)_{i\in I}$ (satisfying $r_{ji}F_j=F_i$ for all $i\le j$), there is recovered a global model satisfying totality of declared total operations, specified domains of partial operations, all mandatory Laws, and prescribed support conditions, whose fragment family is compatibly isomorphic to $(F_i)$.
2. For any two global models $A,B$, every compatible family of local morphisms recovers a unique global structure-preserving morphism $A\to B$.

In other words, the problem is to prove from concrete conditions that the comparison functor constructed from primitive data,

**Equation (3.6)**

```math
\mathcal A_{\mathbb T}\longrightarrow
\varprojlim_{i\in I}\mathcal F_i,
```

is essentially surjective and fully faithful, where the inverse-limit category on the right has strictly compatible families of local objects and strictly compatible families of local morphisms. In schemes fixing carriers, the left-hand side is restricted to models with those carriers and specified maps. Because the whole need not be countable, one uses a directed system of finite parts rather than natural-number sequences in general. Globalization via inverse limits and the question of which finite stage determines an output are taken up in [Chapter 13](../ch13-fragments-and-globalization/) and [Chapter 23](../ch23-finite-determination/), respectively.

The next example shows that even when every finite fragment is realizable as an observation of a global model, if output witnesses or supports keep escaping beyond each finite stage, totality or finite-support conditions can be lost in the limit.

**Example 3.10 (Loss of Totality from Finite Answers).**
Fix the carrier $\mathbb N$ and consider a total operation $f:\mathbb N\to\mathbb N$. For each $n\ge 0$, take the finite fragment that records the answer (true or false) to each graph query on the finite grid $Q_n=\{0,\ldots,n\}^2$. In the finite table $F_n$, answer true to $(i,j)\in Q_n$ if and only if $i\ge 1$ and $j=i$. The tables $(F_n)$ are strictly compatible under table truncation, and each $F_n$ individually is realized as the observation of the total map

**Equation (3.7)**

```math
f_n(0)=n+1,\qquad f_n(i)=i\quad(i\ge1).
```

However, no total map $f:\mathbb N\to\mathbb N$ realizes all $F_n$ simultaneously: if one did, then for sufficiently large $n$ containing $j=f(0)$, the query $(0,j)$ would have to be true, whereas $F_n$ answers false. Because the output witness $n+1$ at each finite stage was allowed to escape outside that stage, totality $\forall x\,\exists y\,G_f(x,y)$ could not be recovered in the limit.

The same phenomenon occurs for value or sequence supports (distinct from declaration support $\mathrm{Supp}$ in Section 3.1). Restricting $0,1$-valued sequences of finite support on $\mathbb N$ to finite initial segments produces all finite $0,1$-sequences. The family of all-ones finite sequences is strictly compatible under restriction, yet the global sequence it determines has infinite support. How value compatibility and global support conditions are coupled within a finite restriction scheme is one of the central issues of Problem 3.9.

## 3.5 Declaration Restriction and Geometric Localization

Finally, we check the direction in which forgetting declarations appears as a homomorphism of coordinate rings in algebraic geometry, and clarify both the difference and the point of contact with localization to open subsets of coefficient spaces.

**Proposition 3.11 (Direction of Coordinate Rings Corresponding to Declaration Forgetting).**
Here a *polynomial Law* means an equation $F=G$ in the polynomial ring $k[Z]$ over a family $Z$ of quantity variables imposed globally; its Law ideal is the ideal generated by the differences $F-G$. A $k$-algebra morphism from the quotient ring to $R$ corresponds to an assignment of values to variables satisfying all Laws.
Take a coefficient ring $k$ and two presentations $V\subseteq W$ consisting of quantity variables and polynomial Laws. Fixing $k$, assume that the $k$-algebra homomorphism of polynomial rings sending each variable of $V$ to the same-named variable of $W$ carries the Law ideal of $V$ into the Law ideal of $W$. Writing $B_V,B_W$ for the respective quotient rings, there is an induced natural $k$-algebra homomorphism $B_V\to B_W$, and forgetting models over any $k$-algebra $R$ is given by precomposition:

**Equation (3.8)**

```math
\mathrm{Hom}_{k\text{-alg}}(B_W,R)
\longrightarrow
\mathrm{Hom}_{k\text{-alg}}(B_V,R).
```

**Proof.**
Inclusion of variables together with the identity on $k$ determines a unique $k$-algebra homomorphism of polynomial rings by the universal property. By hypothesis, this homomorphism maps the Law ideal of $V$ into that of $W$, hence descends to a $k$-algebra homomorphism $B_V\to B_W$ on the quotients. Any $k$-algebra homomorphism $B_W\to R$ specifies values for all variables of $W$ satisfying all Laws of $W$; precomposing with $B_V\to B_W$ retains only the values of variables in $V$, and satisfaction of the Laws of $V$ follows automatically from factorization through $B_V$. This is precisely forgetting models. $\square$

On the other hand, for an open inclusion $\Omega'\subseteq\Omega$ of a single coefficient space, restriction of regular functions goes $\Gamma(\Omega,\mathcal O)\to\Gamma(\Omega',\mathcal O)$; for instance, restricting an affine scheme $\mathrm{Spec}\,B$ to a principal open subset $D(s)$ uses the localization map $B\to B_s$. In principle, maps forgetting declarations and geometric localization maps are distinct constructions.

Nevertheless, as the next example illustrates, a ring homomorphism corresponding to adding declarations (introducing an inverse variable and inverse Law) can simultaneously be identified with localization to a principal open subset.

**Example 3.12 (Absence of a Reverse Ring Map Preserving Shared Variables).**
Over the fixed coefficient ring $\mathbb Q$, consider the two presentations $V=\{x\}$ and $W=\{x,y,xy=1\}$ (with common ring operations and sort declarations included in both). Their coordinate rings and the ring homomorphism corresponding to forgetting are

**Equation (3.9)**

```math
B_V=\mathbb Q[x]\longrightarrow
B_W=\mathbb Q[x,y]/(xy-1),\qquad x\longmapsto\bar x.
```

Suppose there existed a reverse $\mathbb Q$-algebra morphism $\phi:B_W\to B_V$ preserving the shared variable $x$. Setting $q(x):=\phi(\bar y)\in\mathbb Q[x]$, applying $\phi$ to the relation $\bar x\bar y=1$ in $B_W$ yields $xq(x)=1$; evaluating both sides at $x=0$ gives $0=1$, a contradiction. Thus no such reverse ring morphism exists.

Meanwhile, $B_W$ is isomorphic to the localized ring $\mathbb Q[x,x^{-1}]$ (with $\bar y\mapsto x^{-1}$ and $x^{-1}\mapsto\bar y$ mutually inverse $\mathbb Q$-algebra homomorphisms). Therefore, in this example, Equation (3.9) corresponding to declaration forgetting is simultaneously the localization map to the principal open set $D(x)$. This concrete ring map and isomorphism show that declaration-direction locality and geometric-direction locality can be compared directly.

---

In Part I we have constructed the language of signatures and Laws, the semantic category of models and all structure-preserving morphisms, pullbacks along theory interpretations, and strict assembly of objects and morphisms over declaration covers. Coefficient realizations and geometric representations from Part II onward take these objects as input; descent via isomorphisms continues in [Chapter 10](../ch10-descent-of-realizations-and-changes/), reconstruction from compatible families of finite value fragments in [Chapter 13](../ch13-fragments-and-globalization/) and [Chapter 22](../ch22-reconstruction-from-local-models/), and finite determination in [Chapter 23](../ch23-finite-determination/).

[Part I](../#part-i-foundations-of-laws-and-meaning-chapters-13-appendix-a) · [Common Notation](../notation/)
