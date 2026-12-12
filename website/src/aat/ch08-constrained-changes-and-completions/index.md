---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 8: Constrained Changes and Diagram Completions — AAT Monograph"
heading: "Chapter 8: Constrained Changes and Diagram Completions"
eyebrow: "Part III · Chapter 8"
abstract: "Formulates constrained change problems by separating syntactic candidates from independently defined admissible changes, proves completeness for bounded-degree polynomial families with finite free carriers and linear state maps, constructs constrained change families with fixed identifications and diagram completions, and develops paths of one-step changes and state transport."
description: "Chapter 8 of the AAT Monograph: admissibility rules, syntactic vs. semantic change groupoids, polynomial completeness, constrained change families, diagram completions, change paths, and state transport."
order: 110
llmsLabel: "AAT Ch. 8: Constrained Changes and Completions"
sourcePath: "docs/aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md"
---

Specifying a source realization, a fixed part, admissible rules of change, and evaluation conditions to be satisfied determines a change problem.
Its solutions contain actual state maps and operation translations, while preserving the identifications of the fixed part.
In this chapter, we construct the totality of changes satisfying given conditions and investigate its correspondence with syntactic candidates generated from primitive admissibility rules.
Furthermore, completions of fixed diagrams, paths of admissible changes, and state transport are all treated uniformly within the same framework of objects and comparison morphisms.

## 8.1 Syntax, Semantics, and Identification of Admissibility Rules

To treat change problems rigorously, we first define separately the groupoid of syntactic candidates assembled from generation rules and the semantic groupoid of records that independently satisfy Laws, preservation equations, and admissibility conditions.
We then show that when each generation rule and comparison relation satisfies local soundness conditions, an evaluation functor from the syntactic side to the semantic side is determined.

**Definition 8.1 (Types and semantic conditions of admissibility rules).**
We use the semantic category $\mathcal A$ and the change groupoid $\mathcal C$ of Setup 7.1.
An admissibility rule $H$ at fixed coefficients consists of the following four pieces of data:

1. **Types and sets of data.**
   A small set of types $I$, a set of concrete data $X_i$ for each type $i\in I$, and a subset of admissible data $Q_i\subseteq X_i$.
   Data of the output type $*\in I$ are records carrying the carriers and primitive structures of both endpoints, state maps, word translations, correspondences of fixed declarations, and witnesses such as chosen maps or parameters.
   At this stage, records that do not satisfy the Laws or preservation equations are also included in $X_*$.
2. **Generation rules and interpretation formulas.**
   For each generation rule $r:(i_1,\ldots,i_m)\to j$, a parameter set $P_r$, a domain of applicability $\Delta_r\subseteq P_r\times\prod_\nu X_{i_\nu}$, and an interpretation formula $F_r:\Delta_r\to X_j$ ($0$-ary rules with $m=0$ are also allowed).
   Additions or forgettings of sorts, operations, or phases are specified by rules of this type that return the corresponding carriers and maps.
3. **Comparisons of semantic records and the admissible groupoid.**
   Comparison morphisms between records in $X_*$, consisting of structural isomorphisms of both endpoints together with correspondences of fixed data and witnesses that commute with the state maps.
   We denote by $\mathcal B_H$ the groupoid formed by all records and comparison morphisms.
   We let $Q_*$ be the set of records independently satisfying the Laws at both endpoints, the preservation conditions for state morphisms, and any further admissibility conditions, and assume that $Q_*$ is invariant under comparison morphisms.
   We denote by $\mathrm{Adm}_H$ the full subgroupoid of $\mathcal B_H$ spanned by $Q_*$.
   Here, $Q_*$ must **not** be defined by the condition of "lying in the image of the generation rules."
4. **Syntactic expressions, comparison generators, and relations.**
   Finite typed expressions built from the generation rules, comparison generators connecting two expressions of the same output type $*$, and relations between two comparison words with the same source and target.
   To each comparison generator we assign an isomorphism in $\mathcal B_H$ between the records obtained by evaluating its two endpoint expressions.

Evaluation of a typed expression is defined inductively by evaluating subexpressions in turn and applying the interpretation formula $F_r$ when the resulting values lie in the domain of applicability $\Delta_r$.
A closed expression for which all applications are defined is called a **candidate**. When normal forms are used to represent candidates, the normalization rules are also explicitly specified.
Let $\mathcal E_H$ be the free groupoid on the graph whose vertices are candidates of output type $*$ and whose edges are the comparison generators, and let $\mathrm{Syn}_H$ be the quotient groupoid modulo the specified relations.
Here the free groupoid is constructed from finite sequences of edges and formal inverse edges modulo identities and cancellation of adjacent inverses, and the specified relations are imposed closed under composition and inverses.

When varying coefficients or declaration contexts, we also specify how $X_i,P_r,\Delta_r,Q_i$ and comparison morphisms of records are transported.
Change of coefficients and declaration restriction are required to preserve types, domains of applicability, and admissible subsets, and to commute with the interpretation formulas $F_r$.
Comparison generators and their relations are sent to the corresponding symbol changes. We specify unit and two-stage transport comparisons on the candidate side as comparison words, and require their evaluations to agree with the unit and composition comparisons on the record side. We include in the specified relations the coherence equations for naturality, triangle and pentagon identities, and commutation between change of coefficients and declaration restriction for these comparison words. This defines pseudofunctor comparisons on the $\mathrm{Syn}_H$ side as well, corresponding under evaluation to the comparisons on the $\mathrm{Adm}_H$ side following Setup 7.1.
Under this transport on records, $\mathcal B_H$ and $\mathrm{Adm}_H$ form pseudofunctors.
Note that this imposes preservation of the primitive semantic conditions, and does not assume completeness of the syntactic candidates.

**Proposition 8.2 (Soundness of generation rules and the evaluation functor).**
Suppose that each generation rule $r$ of Definition 8.1 produces admissible outputs from admissible inputs, that is,

```math
F_r\left(\Delta_r\cap\left(P_r\times\prod_\nu Q_{i_\nu}\right)\right)
 \subseteq Q_j
```

($0$-ary rules are included in this condition).
Suppose further that both sides of every specified comparison relation evaluate to the same isomorphism in $\mathcal B_H$.
Then evaluation of records and composition of comparison words define a functor

```math
\mathrm{ev}_H:\mathrm{Syn}_H\longrightarrow\mathrm{Adm}_H.
```

Moreover, under the transport conditions of Definition 8.1, this functor is pseudonatural with respect to change of coefficients and context restriction.

**Proof.**
We first show by induction on syntax trees that the evaluation of any candidate (closed expression) is an object of $\mathrm{Adm}_H$.
Leaves yield admissible data by the hypothesis for $0$-ary rules.
At each internal node, by the induction hypothesis all inputs belong to $Q_{i_\nu}$, and by the rule hypothesis on inputs in the domain of applicability, the output belongs to $Q_j$.
Hence the evaluation of a candidate of output type $*$ belongs to $Q_*$, and is therefore an object of $\mathrm{Adm}_H$ satisfying all Laws, preservation equations, and admissibility conditions.

Next we check the action on morphisms. A comparison word is sent to the composite of the isomorphisms assigned to its comparison generators, with formal inverse edges sent to their inverse isomorphisms.
Identities and cancellation of adjacent inverses are preserved by the groupoid axioms, and specified comparison relations evaluate to the same isomorphism by hypothesis.
Thus this assignment is well-defined on the quotient groupoid $\mathrm{Syn}_H$ and gives a functor $\mathrm{ev}_H$ preserving identities and composition.

Finally, we verify commutation of transport with evaluation by induction on syntax trees.
Transporting leaf parameters and applying commutation of $F_r$ with transport step by step at each internal node shows that the two evaluations agree on objects.
For comparison words, the same commutation holds because transport of generating isomorphisms preserves composition and inverses.
The comparison isomorphisms for identity and two-stage transport agree componentwise on each record with those of Definition 8.1, and three-stage coherence holds componentwise as well.
This proves pseudonaturality. $\square$

The hypotheses of Proposition 8.2 are local conditions to be checked individually for each generation rule and each comparison relation.
They do not automatically guarantee soundness of arbitrarily written rules; in the polynomial families below, we verify them directly from the original formulas.
Note that when a one-step admissibility condition is not closed under composition, one either outputs paths carrying witnesses at each step, or imposes the post-composition condition explicitly in the domain of applicability.

**Example 8.3 (When syntactic witnesses are forgotten).**
Suppose we introduce two rule names $r_0,r_1$ that both generate the same identity change, with only identity comparison generators; then the candidate groupoid contains two objects corresponding to the same semantic morphism.
When the semantic side does not retain rule names, the identity comparison between these two does not lift to the candidate side, so the evaluation functor fails to be full.
Adjoining a comparison generator connecting the two rules together with a relation making that comparison unique removes this redundant distinction.
Conversely, if the choice of rule name itself is part of the problem, the rule-name data must also be retained in the semantic records.
In this way, reachability of objects (essential surjectivity) and completeness of comparison morphisms (full faithfulness) are checked separately.

## 8.2 Candidate Generation and Constrained Change Families

In the first half of this section we examine the correspondence between syntactic candidates and semantic change families in polynomial realization modes; in the second half we construct constrained change families imposing fixed endpoint identifications and evaluation conditions.

### Recovery of All Candidates in Polynomial Realizations

The basic tool underlying candidate recovery in polynomial realizations is the following lemma, which uniquely extracts coefficients and matrices from natural maps over all algebras by evaluating at generic elements and standard bases.

**Lemma 8.4 (Extraction of coefficients and matrices via generic elements).**
For any commutative ring $R$ and finite nonnegative integers $m,n$, every natural map $F_S:S^m\to S^n$ defined over all $R$-algebras $S$ is given by evaluation of a unique $n$-tuple of polynomials $p_i\in R[x_1,\ldots,x_m]$.
Furthermore, if each $F_S$ is $S$-linear, then $F_S$ is given by multiplication by a unique matrix $M\in\mathrm{Mat}_{n\times m}(R)$.

**Proof.**
For the generic element $\boldsymbol x=(x_1,\ldots,x_m)$ in the polynomial ring $P=R[x_1,\ldots,x_m]$, set $(p_1,\ldots,p_n)=F_P(\boldsymbol x)$.
For any $R$-algebra $S$ and any $\boldsymbol a\in S^m$, naturality with respect to the evaluation ring homomorphism $P\to S$ yields $F_S(\boldsymbol a)=(p_i(\boldsymbol a))_i$.
Conversely, evaluation of polynomials is natural with respect to ring homomorphisms, and applying it to the generic element $\boldsymbol x$ of $P$ recovers the original polynomial coefficients.

When each $F_S$ is linear, form the matrix $M\in\mathrm{Mat}_{n\times m}(R)$ whose columns are the images of the standard basis under $F_R$.
By naturality, over any $R$-algebra $S$ the images of the standard basis are the columns of $M$, and by $S$-linearity the value on every input is determined as multiplication by $M$.
Conversely, multiplication by a matrix is linear and natural, and evaluation on the standard basis of $R$ recovers the original matrix $M$. $\square$

In this section, "degree at most $d$" means that in the polynomials extracted by Lemma 8.4, all coefficients of monomials with $|\nu|>d$ vanish (the zero polynomial satisfies this condition as well).
This definition does not measure degree merely by values at points of a base field.

**Definition 8.5 (Polynomial candidates and the independent semantic family).**
Fix the following finite data over a base commutative ring $k$, transporting its coefficients along ring homomorphisms:

- Finitely many sorts, a diagram shape presented by finitely many vertices, generating morphisms, and relations, and a rank $n_{v,s}$ for each vertex $v$ and sort $s$.
- Types and degree bounds for total operations, quantities, and observations at each vertex, together with finitely many polynomial Laws (fixed sorts for observation values and external parameters have the same shared carriers as in Proposition 7.9).
- Typed term and word translations for each generating morphism, as well as fixed declarations, fixed diagrams, and their identifications.
- Finitely many polynomial equations $f_i=0$ and unit conditions $g_j\in R^\times$ in the extracted coefficients, matrices, and retained parameters, where the coefficients of $f_i,g_j$ lie in $k$ and these conditions are assumed invariant under comparison morphisms preserving the fixed data. When coordinate-dependent conditions are imposed, those coordinates are included in the fixed data.

We first define the semantic and syntactic groupoids for a fixed translation:

- **The independent semantic family $\mathrm{Adm}_{\mathrm{poly}}(R)$.**
  Objects consist of carriers $S^{n_{v,s}}$ over all $R$-algebras $S$, natural operations, quantities, and observations satisfying the degree bounds, linear natural state maps, identifications of fixed data, and values of retained parameters, satisfying all Laws, preservation equations, and diagram relations over all $R$-algebras.
  The degree bounds and additional conditions $f_i=0,\ g_j\in R^\times$ are read via the coefficients and matrices obtained by evaluating at generic elements and standard bases in Lemma 8.4.
  Morphisms are natural linear isomorphisms of each carrier commuting with all primitive maps, edges, fixed identifications, and retained parameters.
  This definition is stated solely in terms of natural maps and does not include being generated from syntactic candidates as a condition.

- **The family of syntactic candidates $\mathrm{Syn}_{\mathrm{poly}}(R)$.**
  Objects are arrays consisting of all monomial coefficients within the degree bounds, all state matrices, matrices and inverse matrices for fixed identifications, values of retained parameters, and inverses $t_j$ for the unit conditions, satisfying the following equations:
  all residual coefficients of the Laws, preservation equations, and diagram relations vanish; coefficients of fixed declarations equal their specified values; both products of each fixed-identification matrix with its inverse equal the identity matrix; and $f_i=0$ and $t_jg_j=1$ hold.
  Morphisms are families of invertible matrices satisfying the commutation equations with all primitive maps, edges, fixed identifications, and parameters, with identities and composition given by identity matrices and matrix multiplication.

The admissibility rule $H_{\mathrm{poly}}$ generating these syntactic candidates is the rule that expands polynomial expressions built from finite sums and products into monomial coefficients and takes the coefficient array as normal form.
It uses matrices with variables for all entries of the specified types as state maps, and invertible matrices together with their inverses for fixed identifications and comparison morphisms.
Its domain of applicability consists of the residual and unit equations above, and its comparison relations are the equations of matrix multiplication, identity matrices, and inverses.
In the framework of Definition 8.1, this specifies coefficient arrays, matrices, and records as types, coefficients as $P_r$, and polynomial/matrix evaluation as $F_r$.
Hence the candidate groupoid represented in normal form coincides with $\mathrm{Syn}_{\mathrm{poly}}$ above.
Because the inverse $t_j$ of a unit is unique whenever it exists, it introduces no new choice, and no rule forgetting arbitrary additional witnesses is included in this family.

When multiple translations are permitted, we also specify an index groupoid formed by those translations.
A comparison between indices carries a theory isomorphism and sort correspondence at each vertex matching the corresponding ranks, such that term substitution preserves degree bounds, fixed conditions, and additional conditions.
State matrices along such a comparison have type $S^{n_{v,s}}\to S^{n'_{v,\alpha_v(s)}}$.
Objects retain the translation index, and morphisms are pairs of such a theory isomorphism and all invertible state matrices.
As comparisons between two edge translations, we take all those satisfying the total-category comparison equations of Theorem 7.6.
Thus specified comparisons including permutations of sorts can be treated with the same index on both the syntactic and semantic sides.

**Theorem 8.6 (Completeness of candidate generation for finite free polynomial families).**
The evaluation functor of Definition 8.5 yields, for every commutative $k$-algebra $R$, an equivalence of groupoids

```math
\mathrm{ev}_{\mathrm{poly}}:
\mathrm{Syn}_{\mathrm{poly}}(R)\xrightarrow{\sim}\mathrm{Adm}_{\mathrm{poly}}(R).
```

This correspondence is natural with respect to arbitrary changes of coefficients and with respect to context restrictions of Construction 7.5 that retain the supports of the translations, fixed conditions, and additional conditions.
Moreover, for finite locally free families where bases are chosen locally, it likewise yields recovery of all objects and comparisons via the descent of Proposition 7.9.

**Construction and Proof.**
We organize the construction and proof into five stages.

**1. Construction of candidates and comparison generators.**
For each output component of each operation $f$, introduce coefficient variables $c_{f,i,\nu}$ for monomials $\boldsymbol x^\nu$ ($|\nu|\le d_f$) in the input variables, and generate candidate operations as finite sums $\sum_\nu c_{f,i,\nu}\boldsymbol x^\nu$.
For each state comparison, place a matrix whose entries of the specified type are independent variables; for trivializations of fixed parts, place variables for both the matrix and its inverse and impose that both products equal the identity matrix.
Substitute these expressions into the Laws, term translations, preservation equations, and diagram relations, and set all monomial coefficients in every output component to $0$ as residuals.
Fixed declarations are encoded by equating their coefficients to the specified values, and fixed diagrams by commutation equations.
Additional conditions are imposed by $f_i=0$ and $t_jg_j=1$ from Definition 8.5.

Syntactic expressions built from sums and products are expanded into polynomials in the coefficient arrays, identifying expressions that yield the same coefficient array.
Comparison generators are invertible matrices on each carrier satisfying the commutation equations for operations, all edges, and fixed data.
Invertibility is expressed equationally by the existence of an inverse matrix, and comparison relations use the equations for matrix multiplication, identity matrices, and inverses.
In this way, all invertible matrices are included as candidates rather than restricting comparisons to special matrices.
Since an inverse matrix is unique if it exists, no extraneous choice remains in this presentation.

**2. Verification of soundness.**
Evaluating any candidate above, the vanishing of all residual coefficients implies that all Laws and preservation equations hold for all inputs over any $R$-algebra.
Since the diagram relations hold as well, composition of generating morphisms descends to a diagram on the presented small category.
Matrix commutation equations yield semantic comparisons, and matrix-multiplication relations hold entrywise.
The additional polynomial conditions $f_i=0$ hold with the same coefficients, and $t_jg_j=1$ guarantees the unit conditions $g_j\in R^\times$.
This verifies directly from the original formulas the soundness conditions of Proposition 8.2 for generation rules and comparison relations, yielding the evaluation functor $\mathrm{ev}_{\mathrm{poly}}$.

**3. Recovery of all objects.**
Conversely, take an independently given semantic object from $\mathrm{Adm}_{\mathrm{poly}}(R)$.
Using Lemma 8.4, extract the monomial coefficients of each operation from its value at the generic element, and extract the matrix of each state comparison.
The degree-bound hypothesis guarantees that all coefficients lie within the specified finite set of monomials.
Evaluating the Laws and preservation equations at generic elements of polynomial rings forces all residual coefficients to vanish; diagrams and identifications of fixed parts are read off as matrices whose commutativity satisfies the corresponding equations.
Since the additional conditions on the semantic side are defined using these extracted coefficients, $f_i=0$ holds, and setting $t_j$ to be the unique inverse of each unit $g_j$ satisfies $t_jg_j=1$.
This produces a syntactic candidate. By Lemma 8.4, re-evaluating this candidate recovers all the original natural maps, and conversely evaluating a candidate and then extracting coefficients returns the original array.
This establishes essential surjectivity on objects and mutual inverseness.

**4. Recovery of all comparison morphisms.**
Any semantic comparison isomorphism likewise corresponds by Lemma 8.4 to a unique family of invertible matrices.
Its naturality and commutation equations with fixed conditions transfer via evaluation at generic elements to the comparison equations on the candidate side.
Conversely, every candidate comparison evaluates to such an isomorphism.
If two comparisons evaluate to the same isomorphism, their values on the standard basis agree, so their matrices coincide and they are identified by the comparison relations.
Hence the map on every morphism set is bijective, and identities and compositions match via identity matrices and matrix products.

**5. Naturality and extension to multiple translations.**
Change of coefficients along a ring homomorphism $R\to R'$ is constructed by sending the extracted coefficients and matrix entries along the ring homomorphism.
By Lemma 8.4, this agrees with restricting the original natural maps to $R'$-algebras.
Sums, products, term substitutions, and generation of residual coefficients commute with ring homomorphisms and preserve equations, and inverses of units are mapped to inverses of units, preserving the additional conditions as well. Hence naturality holds without assuming flatness.
Under context restriction, one simply extracts the coefficients belonging to the retained declarations and their supports, reducing to the same extraction.
When multiple translations are permitted, the types of matrices are transported according to the sort correspondences of the theory isomorphisms of Definition 8.5.
Evaluation of term substitution commutes with substitution of coefficients, and specified comparisons preserve degree bounds and additional conditions.
Any semantic comparison recovers the same theory index and unique state matrices, so all morphism sets between indices are also recovered.
This establishes the natural equivalence between evaluation and recovery. $\square$

A complete description of objects and comparison equations in the presence of fixed diagrams is given in Section 8.3.
Note that the polynomial realization mode used in Theorem 8.6 is the mode constructed in Proposition 7.9.
When dealing with finite locally free carriers, coefficient extraction commutes with basis changes on overlaps of local trivializations, so descent for objects and all morphisms from Proposition 7.9 applies.
Vanishing of additional equations is reflected by faithful flatness, and unit conditions descend as well. When a basis-change comparison alters the coefficient representation, the value of $g_j$ may change, but by the assumed invariance of the conditions the transported $g_j$ is again a unit. Sending the inverse variable to the unique inverse $t_j=g_j^{-1}$ of the transported value ensures agreement under two-stage comparisons and hence satisfies the cocycle condition; thus local records including inverses descend.
Therefore the local equivalence between candidates and semantics induces an equivalence of descent data, giving an equivalence over all locally free families.

**Example 8.7 (All linear comparisons of ledgers).**
Fix the module structures of the single ledger $D=R$ and the split ledger $R^2$, and vary linear maps $p:R^2\to R$ and $i,j:R\to R^2$.
Define `apply` by $v\mapsto v+i(u)$, `compact` by $v\mapsto v+j(t)$, and `read` by $p$.
Specify the comparison to the single ledger to be $p$ and the translation of `compact` to be the empty word, and on the semantic side quantify over all natural linear maps $p,i,j$ over all $R$-algebras.
By Lemma 8.4, these are uniquely represented as

```math
p=(a,b),\qquad i=(c,d)^{\mathsf T},\qquad j=(r,s)^{\mathsf T}.
```

The preservation conditions for `apply` and `compact` are equivalent respectively to

```math
ac+bd=1,\qquad ar+bs=0
```

(necessity follows immediately by substituting $v=0,u=1,t=1$, and sufficiency by linear substitution).
Hence all coefficient candidates for this change problem are represented by the affine scheme $\mathrm{Spec}\,R[a,b,c,d,r,s]/(ac+bd-1,ar+bs)$.
Comparison isomorphisms are invertible matrices preserving these maps, and Theorem 8.6 recovers all of them as well.
Fixing the basis and $p=(1,1)$ yields $i=(\lambda,1-\lambda)^{\mathsf T}$ and $j=(\mu,-\mu)^{\mathsf T}$, so all candidate coefficients are represented by $R[\lambda,\mu]$.
Under this fixed presentation, preservation of all operation words in Example 7.3 is obtained.

### The Totality of Changes Satisfying Evaluation Conditions

Next, for an independent groupoid of admissible changes, we construct the constrained change family obtained by imposing a fixed identification of the source or target endpoint together with an evaluation condition that may depend on that identification.

**Construction 8.8 (Constrained change family with fixed identification).**
Write $\mathcal C_H=\mathrm{Adm}_H$ for the groupoid of independent admissible changes, and choose one of the source or target functors $\partial\in\{s,t\}$.
For a coefficient ring $R$ and a realization $a\in\mathcal M(R)$, define over all $R$-algebras the 2-fiber product

```math
\mathcal B^{\partial}_{a,H}
 =\mathcal C_H\mathbin{\times^{(2)}_{\partial,\mathcal M,a}}\mathrm{Spec}\,R,
```

where $\mathrm{Spec}\,R$ denotes the terminal-object functor on $R$-algebras.
An object over an $R$-algebra $S$ is a pair $(c,\alpha)$ consisting of $c\in\mathcal C_H(S)$ and an endpoint isomorphism $\alpha:\partial(c)\cong a_S$, and a morphism is an isomorphism $\gamma:c\cong c'$ satisfying $\alpha'\partial(\gamma)=\alpha$.

Next, specify a set-valued functor $E$, a subfunctor $V\hookrightarrow E$, and an evaluation $\widetilde v:\mathcal B^{\partial}_{a,H}\to E_R$ that may also take the fixed identification as input.
We assume that $\widetilde v$ is invariant under the comparison morphisms above and natural with respect to change of coefficients, and we read $E,V$ as discrete groupoids.
Then we define the **constrained change family** by the 2-fiber product

**Equation (8.1)**

```math
\mathcal F^{\partial}_{a,H,V}
 =\mathcal B^{\partial}_{a,H}\mathbin{\times^{(2)}_{E_R}}V_R.
```

Concretely, an object over $S$ is a triple

```math
(c,\alpha,e),\qquad
\alpha:\partial(c)\xrightarrow{\sim}a_S,\quad e\in V(S),\quad
\widetilde v(c,\alpha)=e\text{ in }E(S),
```

and a morphism is a $\gamma$ satisfying $\alpha'\partial(\gamma)=\alpha$ and $e'=e$ (if $c$ includes identifications of a fixed diagram, $\gamma$ preserves those as well).
Since $V\hookrightarrow E$ is a subfunctor, $e$ is uniquely determined whenever it exists.
When $\partial=s$, we abbreviate this to $\mathcal F_{a,H,V}$.
An evaluation $v:\mathcal C_H\to E$ independent of the fixed identification is the special case pulled back via $\widetilde v(c,\alpha)=v(c)$.
Because requirements on the fixed realization $a$ in general depend on the identification $\alpha$, we first form the endpoint-fixed fiber $\mathcal B^{\partial}_{a,H}$ and then apply the evaluation.
When families of coefficients are not used, we replace $\mathrm{Spec}\,R$ by the one-point groupoid and take $E,V$ to be sets in the same construction.

Furthermore, we construct a presentation $\widehat{\mathcal C}_H$ that retains changes transported along isomorphisms together with their original records.
Let $\Phi_H:\mathcal C_H\to\mathcal C$ be the forgetful functor extracting the actual change from a record.
Objects of $\widehat{\mathcal C}_H$ are triples $(c,b,\theta:\Phi_H(c)\xrightarrow{\sim}b)$ (where $b$ is an arbitrary object of $\mathcal C$), and comparison morphisms are pairs $(\gamma:c\to c',\ \delta:b\to b')$ satisfying $\delta\theta=\theta'\Phi_H(\gamma)$.
Identities and composition are defined componentwise, and source and target are taken from $b$. Because the original record $c$ is retained, its fixed data and witnesses are preserved intact.

In this presentation $\widehat{\mathcal C}_H$, an object of the endpoint-fixed fiber is $(c,b,\theta,\alpha:\partial b\cong a_S)$, and we define its evaluation by $\widehat v(c,b,\theta,\alpha)=\widetilde v(c,\alpha\,\partial\theta)$.
From the comparison conditions $\delta\theta=\theta'\Phi_H(\gamma)$ and $\alpha'\partial\delta=\alpha$, it follows that $(\alpha'\partial\theta')\partial\Phi_H(\gamma)=\alpha\partial\theta$, so $\widehat v$ inherits comparison invariance from $\widetilde v$.
Change of coefficients and declaration restriction transport all components, inserting the comparison isomorphisms of the forgetful functor $\Phi_H$ where needed.

The reason for introducing this auxiliary presentation $\widehat{\mathcal C}_H$ is that it is not always possible to strictly fix an endpoint inside $\mathcal C_H$ itself.
Indeed, in the semantic category of sets, if the sole record is $\mathrm{id}_{\{0\}}$ with only the identity comparison morphism, then the fiber with identifications to $a=\{1\}$ is nonempty, yet no original record has source strictly equal to $a$.
$\widehat{\mathcal C}_H$ is the presentation that handles actual changes transported by isomorphisms strictly together with their original records and witnesses in such situations as well.

**Corollary 8.9 (All independent solutions and recovery from candidates).**
The groupoid $\mathcal F^{\partial}_{a,H,V}$ of Equation (8.1) is the groupoid of all independent changes whose chosen source or target is identified with $a$, satisfying the admissibility and fixed conditions, and whose evaluation lies in $V$.
For the polynomial families of Theorem 8.6, the evaluation functor from the groupoid of syntactic candidates subject to the same conditions yields a natural equivalence.
Furthermore, the constrained groupoid strictly fixing $\partial b=a_S$ and $\alpha=\mathrm{id}$ using $\widehat{\mathcal C}_H$ is also equivalent to the full groupoid of solutions of Equation (8.1).

**Proof.**
The description of objects and morphisms in Construction 8.8 directly gives the groupoid of all independent solutions.

We verify recovery from candidates in the polynomial families.
On the candidate side, to the state maps, word translations, and invertible matrices recovered in Theorem 8.6 we adjoin the matrix of the fixed identification $\alpha$ and its inverse, together with the evaluation condition.
The recovery of Theorem 8.6 is fully faithful on all comparison morphisms, and the endpoint condition $\alpha'\partial(\gamma)=\alpha$ translates to the same commutation equation.
The evaluation on the candidate side is obtained by pulling back $\widetilde v$ along this data recovery, and by comparison invariance any candidate transported by equivalence carries the same value $e$.
Thus extraction and evaluation return the original $(c,\alpha,e)$ and commute with change of coefficients.

Next, we prove the equivalence with the strictly fixed presentation using $\widehat{\mathcal C}_H$ in two steps.
First, from the fiber with isomorphisms over $\widehat{\mathcal C}_H$ to the original fiber, send
$(c,b,\theta,\alpha,e)\longmapsto(c,\alpha\,\partial\theta,e)$,
and in the reverse direction send $(c,\beta,e)$ to $(c,\Phi_H(c),\mathrm{id},\beta,e)$.
For a comparison morphism $\gamma$, the component $\delta$ is uniquely determined by $\delta=\theta'\Phi_H(\gamma)\theta^{-1}$, and the endpoint commutation condition is equivalent to that of the original fiber.
Hence all morphism sets are recovered, and $(\mathrm{id}_c,\theta)$ gives a natural isomorphism for the round-trip. By definition of the evaluation, $e$ agrees as well.

Second, write the actual morphism of $b$ as $h:A\to B$.
When fixing the source ($\partial=s$), set $h^s=h\alpha^{-1}:a_S\to B$ and form $\rho=(\alpha,\mathrm{id}_B):b\cong b^s$; when fixing the target ($\partial=t$), set $h^t=\alpha h:A\to a_S$ and form $\rho=(\mathrm{id}_A,\alpha):b\cong b^t$.
In either case, $\partial\rho=\alpha$.
Send $(c,b,\theta,\alpha,e)$ to the strictly fixed object $(c,b^{\partial},\rho\theta,\mathrm{id},e)$.
Since the original record $c$ is left untouched and only the new actual change and identification are placed in the presentation, this always defines an object.
Its evaluation value agrees as well: $\widetilde v(c,\partial(\rho\theta))=\widetilde v(c,\alpha\partial\theta)$.
A comparison morphism $(\gamma,\delta)$ is sent to $(\gamma,\rho'\delta\rho^{-1})$, whose endpoint component is $\alpha'\partial\delta\alpha^{-1}=\mathrm{id}$.
On strictly fixed objects this operation is the identity, and on general objects $(\mathrm{id}_c,\rho)$ gives a natural isomorphism for the round-trip.
This yields the equivalence with the strictly fixed presentation.
Since all constructions above use only composition, inverses, and componentwise transport, they are pseudonatural with respect to change of coefficients and admissible declaration restrictions, coherently with the comparison isomorphisms of Setup 7.1 and Definition 8.1. $\square$

To obtain a concrete geometric representation for Equation (8.1), we impose polynomial conditions on the evaluation side as well.
Specifically, suppose that on the finite chart of Theorem 8.6 augmented with the matrix of the fixed identification and its inverse, $\widetilde v$ is given by polynomial evaluation, and the subfunctor $V$ is specified by finitely many equations $f_i=0$ and unit conditions $g_j\in S^\times$.
We adjoin the matrices for the specified isomorphism at the chosen endpoint and its inverse together with their commutation equations, and further impose $f_i(\widetilde v)=0$ and $t_jg_j(\widetilde v)=1$ with new variables $t_j$.
Because the inverse of a unit is unique, the entire datum of Equation (8.1) is completely recovered from a point of this affine chart.
As comparison isomorphisms, we retain all those satisfying the matrix equations of Theorem 8.6 together with $\alpha'\partial(\gamma)=\alpha$.
This yields a scheme representation for problems preserving bases and a groupoid representation for problems forgetting bases.
For general $E,V$, we use the solution functor of Equation (8.1) directly.

Note that when transport of records and witnesses along endpoint isomorphisms can be constructed inside $\mathcal C_H$ itself and is known to preserve admissibility, one can also strictify by using the transported record directly as an object of $\mathcal C_H$.
For a general admissibility rule $H$, one uses the strictly fixed presentation of $\widehat{\mathcal C}_H$ as established in Corollary 8.9.

Also, if one replaces the subfunctor $V\hookrightarrow E$ by a general map $V\to E$, Equation (8.1) classifies choices of lifts as well.
For instance, taking constant functors $E=\{*\}$ and $V=\{0,1\}$ produces two lifts for a single candidate.
We therefore distinguish this clearly from the "satisfying a condition" situation where $V\hookrightarrow E$ is a subfunctor.

Furthermore, objects of $\mathcal F(R)$ are global solutions over the fixed ring $R$, whereas solutions after passing to a cover are local solutions.
The assertion that every fiber is nonempty is likewise distinct from the existence of a section choosing solutions naturally over all points of the base.
For example, even when every fiber of a group homomorphism is nonempty, there may exist no section that is a group homomorphism; a concrete example will be constructed in Chapter 9.

**Problem 8.10 (Completeness for general admissibility rules).**
For general admissibility rules $H$ involving auxiliary sorts, phases, relations, partial operations, and infinite carriers, recover all objects and comparison morphisms of the independently specified $\mathrm{Adm}_H$ from the syntactic side $\mathrm{Syn}_H$.
Investigate the definability of each admissible class, normal forms, and witnesses intrinsic to the semantic problem, and identify missing generation rules or comparison relations.
For example, if the semantic side permits the natural map $x\mapsto x^2$ while candidates are restricted to degree at most $1$, comparing the degree-$2$ coefficient at the generic element over $R=\mathbb Z$ detects the missing object; likewise, Example 8.3 illustrates missing comparison morphisms.
Through such checks, the task is to construct the equivalence from the candidate presentation of Corollary 8.9 to all solutions, together with its naturality, in the general setting.

## 8.3 Completions Preserving Fixed Diagrams and Trivializations

In the previous section we fixed one endpoint of a single change, but in many design and repair problems one must complete a remaining diagram while preserving a subdiagram of multiple realizations and morphisms equipped with a trivialization (fixed identification).
In this section, we construct the totality of such diagram completions from primitive presentations and establish strictification and naturality under changes of presentation.

**Definition 8.11 (Completions of a fixed diagram).**
Fix a small category $J$, a subcategory $K_{\mathrm{fix}}\hookrightarrow J$, and a diagram $d:K_{\mathrm{fix}}\to\mathcal A$.
A **completion** of $d$ is a pair $(D,\alpha)$ consisting of a diagram $D:J\to\mathcal A$ and a natural isomorphism $\alpha:D|_{K_{\mathrm{fix}}}\xrightarrow{\sim}d$.
A comparison morphism $\beta:(D,\alpha)\to(D',\alpha')$ between two completions is a natural isomorphism $\beta:D\xrightarrow{\sim}D'$ satisfying, on the fixed subcategory,

**Equation (8.2)**

```math
\alpha'\circ\beta|_{K_{\mathrm{fix}}}=\alpha.
```

We denote by $\mathcal D_{J,K_{\mathrm{fix}},d}$ the groupoid of all completions and comparison morphisms.
Note that edges of the diagram $D$ are allowed to be non-invertible semantic morphisms.

**Theorem 8.12 (All completions from primitive presentations and naturality).**
Using the semantic category of Setup 7.1, read the presentation at each vertex and the comparison presentation on each edge via the mixed interpretations of Construction 7.5.
The primitive structures of the fixed diagram $d$ are fixed in the sense of fixed parts in Definition 2.2.
In the total category, take the family of presentations indexed by the theory at each vertex, the translation on each edge, the theory components of the fixed identifications, and their commutation equations.
Then all comparison presentations for completions can be constructed from primitive declarations, and their evaluation yields an equivalence to $\mathcal D_{J,K_{\mathrm{fix}},d}$. Moreover,

```math
\mathcal D_{J,K_{\mathrm{fix}},d}
\simeq\mathrm{Fun}(J,\mathcal A)^{\simeq}
\mathbin{\times^{(2)}_{\mathrm{Fun}(K_{\mathrm{fix}},\mathcal A)^{\simeq}}}\{d\}
```

holds, and this groupoid is also equivalent to the subgroupoid satisfying the strict fixing conditions $D|_{K_{\mathrm{fix}}}=d$ and $\alpha=\mathrm{id}$ (with comparison morphisms equal to the identity on the fixed subcategory).
These evaluations and recoveries are pseudonatural with respect to the changes of coefficients and context restrictions of Setup 7.1 and Construction 7.5, as well as restrictions of diagram shapes.
Furthermore, if a change of presentation with evaluation and recovery of objects and all semantic morphisms yields an equivalence of semantic categories, then the completion groupoids for the fixed diagram and its image under the equivalence are equivalent, and this equivalence preserves restrictions and composition.

**Proof.**
We prove in turn the construction for a fixed theory, the extension to the total category, the equivalence with strict fixing, naturality, and the response to changes of presentation.

**1. Construction from primitive presentations for a fixed theory.**
Fix a single theory first. Place declarations of the primitive structure at each vertex $j\in J$, and place the map declaration $H_e$ and preservation equations of Construction 7.5 on each morphism $e:j\to l$.
Shared fixed sorts are not duplicated, and we impose $H_{\mathrm{id}_j}=\mathrm{id}$ and $H_{fe}=H_fH_e$.
At each vertex $j$ of the fixed subcategory $K_{\mathrm{fix}}$, place maps $A_j,B_j$ between $D(j)$ and the specified structure $d(j)$ (with the carriers and primitive maps of $d(j)$ fixed and comparisons on $d(j)$ taken to be the identity).
Impose the preservation equations for both maps, the inverse relations $A_jB_j=\mathrm{id}$ and $B_jA_j=\mathrm{id}$, and for each edge $e:j\to l$ in the fixed part, the naturality equation $A_lH_e=d(e)A_j$.
This is a mixed interpretation in the sense of Construction 7.5 reading each declaration group independently, without imposing common local splitting of the additional maps with the endpoints.

**2. Extension to the total category.**
In the total category, use the projection to theories $\pi:\mathcal A_{\mathrm{tot}}\to\mathbf T_\sigma$.
An index is a pair consisting of a functor $\vartheta:J\to\mathbf T_\sigma$ and a natural isomorphism $\gamma:\vartheta|_{K_{\mathrm{fix}}}\cong\pi d$.
At each vertex $j$ place a $\vartheta(j)$-model $D(j)$, and on each edge $e:j\to l$ place a mixed interpretation $H_e:D(j)\to\vartheta(e)^*D(l)$.
Use $H_{fe}=\kappa_{\vartheta(e),\vartheta(f)}\,\vartheta(e)^*H_f\,H_e$ for composition and $\eta$ of Setup 7.1 for identities.
Decompose each fixed-edge semantic morphism as $d(e)=(\delta_e,k_e)$ (with $\delta_e=\pi d(e)$ and $k_e:d(j)\to\delta_e^*d(l)$), place isomorphisms $A_j:D(j)\cong\gamma_j^*d(j)$ and their inverses on the fixed part, and impose

```math
\kappa_{\vartheta(e),\gamma_l}\,\vartheta(e)^*A_l\,H_e
 =\kappa_{\gamma_j,\delta_e}\,\gamma_j^*k_e\,A_j
```

(both sides have the same codomain $(\gamma_l\vartheta(e))^*d(l)=(\delta_e\gamma_j)^*d(l)$).
A comparison between indices is a natural isomorphism $\lambda:\vartheta\cong\vartheta'$ satisfying $\gamma'\lambda|_{K_{\mathrm{fix}}}=\gamma$, equipped with state isomorphisms at each vertex satisfying the total-category commutation equations of Theorem 7.6 on all edges and fixed identifications.
Thus theory isomorphisms are also retained as part of all comparisons.

**3. Evaluation, recovery, and equivalence with the 2-fiber product.**
Evaluating the presentation above yields an actual functor $D:J\to\mathcal A$ from the identity and composition equations, and a natural isomorphism $\alpha:D|_{K_{\mathrm{fix}}}\xrightarrow{\sim}d$ from $A_j$ and their inverses.
Conversely, any completion $(D,\alpha)$ determines $\vartheta=\pi D$ and $\gamma=\pi\alpha$ in the total category, and substituting its carriers, primitive maps, edges, and fixed-identification components gives an interpretation of the presentation satisfying all relations.
Both correspondences return all components verbatim.
A comparison morphism consists of vertexwise isomorphisms commuting with all edges and satisfying Equation (8.2), $\alpha'\beta|_{K_{\mathrm{fix}}}=\alpha$ (in the fixed-theory presentation, $A_j'\beta_j=A_j$), so all morphism sets are mutually recovered as well.
Since the objects and morphisms of the 2-fiber product on the right-hand side of the theorem are the exact same data, the desired equivalence follows.
Note that for a finitely presented small category $J$, the same construction is carried out using only generating edges and relations, whereas for a general small category all edges and composition relations are retained.

**4. Equivalence with strict fixing.**
To obtain a strictly fixed completion, define at each vertex
$D^s(j)=d(j),\ a_j=\alpha_j$ for $j\in K_{\mathrm{fix}}$, and
$D^s(j)=D(j),\ a_j=\mathrm{id}$ for $j\notin K_{\mathrm{fix}}$,
and define $D^s(e)=a_lD(e)a_j^{-1}$ for each edge $e:j\to l$ (read with total-category composition in the total category).
Since intermediate $a_j^{-1}a_j$ cancel in compositions of adjacent edges, $D^s$ is a functor, and on edges of the fixed part naturality of $\alpha$ gives $D^s(e)=d(e)$.
A comparison morphism $\beta$ is sent to $\beta_j^s=a_j'\beta_ja_j^{-1}$, which is the identity on the fixed part by Equation (8.2).
The family $a:D\cong D^s$ gives a natural isomorphism for the round-trip, establishing the equivalence with the strictly fixed subgroupoid.

**5. Pseudonaturality under change of coefficients, context restriction, and diagram-shape restriction.**
Let $F$ denote a change-of-coefficients or admissible declaration-restriction functor.
Each edge is sent to $F(D(e))$ and each fixed identification to $F(\alpha_j)$; evaluating from the presentation first applies the same $F$ to each primitive component.
Composition equations are preserved by $F(H_fH_e)=F(H_f)F(H_e)$, and strictification by $F(a_lD(e)a_j^{-1})=F(a_l)F(D(e))F(a_j)^{-1}$.
Equations involving $\kappa,\chi$ in the total category transfer to the same commutative diagrams by the coherence conditions of Setup 7.1.
Two-stage and three-stage change comparisons agree at every vertex and edge with the comparison isomorphisms of Setup 7.1.
Restriction to a subdiagram merely retains a subset of vertices and edges, and thus preserves all equations and these comparisons verbatim.

**6. Response to equivalences of semantic categories from changes of presentation.**
Finally, let $F:\mathcal A\simeq\mathcal A'$ be the equivalence of semantic categories induced by a change of presentation, and let $\delta:Fd\cong d'$ be the specified comparison for the fixed diagram.
Sending a completion $(D,\alpha)\mapsto(FD,\delta\,F\alpha)$ and a comparison morphism $\beta\mapsto F\beta$ preserves all commutation equations by functoriality.
Choosing a quasi-inverse $G$ of $F$ with unit $\eta:\mathrm{Id}\cong GF$, one assigns to $(D',\alpha')$ the diagram $GD'$ with fixed identification $\eta_d^{-1}G(\delta^{-1}\alpha'):(GD')|_{K_{\mathrm{fix}}}\cong d$.
Naturality of the unit and counit provides round-trip natural isomorphisms preserving all edges and fixed identifications, and recovery of all comparison morphisms follows from full faithfulness of $F$.
Composition of two changes of presentation matches composition of the component functors and commutes with restriction of diagrams.
In the case of polynomial candidates, applying the coefficient extraction and evaluation of Theorem 8.6 to all vertices, edges, and identifications is precisely this construction. $\square$

Imposing an admissibility condition $H$ and an evaluation condition $V$ on this completion groupoid $\mathcal D_{J,K_{\mathrm{fix}},d}$ yields a constrained change family with a fixed diagram.
In the finite free polynomial families of Theorem 8.6, the construction above of vertices, edges, inverse matrices, and relations completely recovers all syntactic candidates as well.
When strictifying after imposing a general admissibility rule $H$, we replace the forgetful target in Construction 8.8 by the completion groupoid, and use the presentation carrying the original admissible record, an actual completion, and an identification between them.
Post-composing the isomorphism $D\cong D^s$ constructed in Theorem 8.12 onto this identification yields a strict completion while retaining the original witnesses.
Evaluations are read along the identification with the original record, and all solutions are recovered by the same comparison equations as in Corollary 8.9.

**Example 8.13 (A square with two fixed edges).**
Let the diagram shape $J$ be the commutative square consisting of two paths $0\to1\to3$ and $0\to2\to3$ together with the equality of their composites, and let the fixed subcategory $K_{\mathrm{fix}}$ consist of the two edges $f:A\to B$ and $g:A\to C$.
A strictly fixed completion is a triple consisting of an object $Z$ and morphisms $u:B\to Z$, $v:C\to Z$ satisfying $uf=vg$.
A comparison morphism is an isomorphism $z:Z\xrightarrow{\sim}Z'$ satisfying $zu=u'$ and $zv=v'$.
In the non-strict presentation, three fixed identifications to $A,B,C$ are also recorded and preserved by Equation (8.2).
For example, in the semantic category of bare sets with $A=B=C=\{*\}$ and $f=g=\mathrm{id}$, a completion is a set equipped with a distinguished point $z_0\in Z$, and a comparison morphism is a bijection preserving $z_0$.
Thus objects and all comparison morphisms are directly recovered from the two fixed edges and their identifications.

## 8.4 Admissible One-Step Changes and Paths

When stacking multiple changes step by step, one needs a groupoid of paths retaining the admissibility rules and witnesses at each individual step.
Here we formalize paths of admissible changes using the nerve structure of Theorem 7.7, and analyze the interaction between changing coefficients and phase state Laws through concrete examples.

From a one-step admissibility rule, we form a groupoid $\mathcal E\to\mathcal C$ retaining actual maps and the required witnesses.
The groupoid of paths of length $n$ is obtained by imposing fixed conditions on the start, end, and intermediate stages, together with evaluation conditions, on the 2-fiber product

```math
\mathrm{Path}_{H,n}=
\underbrace{\mathcal E\mathbin{\times^{(2)}_{\mathcal M}}\cdots
\mathbin{\times^{(2)}_{\mathcal M}}\mathcal E}_{n\text{ factors}},\qquad
\mathrm{Path}_{H,0}=\mathcal M.
```

Adjacent steps are connected by designated isomorphisms between the previous target and the next source.
The map $\mathrm{Path}_{H,n}\to\mathcal C$ composing the edges across these isomorphisms is constructed by Theorem 7.7.
Concatenating two paths concatenates their sequences of edges, and the map to the totality of changes sends this to their composite; unit and associativity coherence follow from Theorem 7.7.

Note that whether a one-step evaluation condition also holds for the composite change depends on the chosen evaluation condition.
For instance, for an evaluation counting one-step length as $1$, a two-step path has length $2$.
Moreover, subdividing one step into multiple steps requires retaining admissibility of each new edge, equality of their composite with the original morphism, and evaluations of the added intermediate states.
By this construction, different paths realizing the same endpoint morphism remain distinguished.

In the two examples below, we illustrate the breakdown of a phase state Law under a path of coefficients (Example 8.14), and the procedure for recovering a repaired formula together with its state Law by enlarging the admissibility rule (Example 8.15).

**Example 8.14 (Legality of coefficient points and phase state Laws).**
Impose the coefficient Law $\mu\delta=0$ on coefficients $\delta,\mu$.
Take the states of the `Idle` phase to be $(B,C)$, and the states of the `Busy` phase to be triples $(B,C,z)$ satisfying the state Law $\mu(z-C)=0$, with operations

```math
\begin{aligned}
\mathrm{begin}(B,C)&=(B,C,C),\\
\mathrm{apply}^{\mathrm{Busy}}_u(B,C,z)&=(B+(1-\delta)u,C+\delta u,z),\\
\mathrm{finish}(B,C,z)&=(B+\mu z,(1-\mu)C)
\end{aligned}
```

(with `apply` in `Idle` given by the same formula on the first two components).
After `begin`, the left-hand side of the state Law is $0$; after `apply` in `Busy`, it becomes $\mu(z-C)-\mu\delta u=0$.
Taking the observation `read` to be $B+C$, `begin` preserves `read`, `apply` increases `read` by $u$, and the change in `read` under `finish` is $\mu(z-C)=0$.
Translating `begin` and `finish` to the empty word, Theorem 7.2 yields preservation of all permitted paths.

Now take $R=\mathbb Q$ and consider the path moving the coefficient point sequentially through $(\delta,\mu)=(1,0),(0,0),(0,1)$.
All three points satisfy the coefficient Law $\mu\delta=0$.
However, if we keep the `Busy` state $(B,C,z)=(0,1,0)$, which is legal at the initial point $(1,0)$, with the same three components all the way to the final point $(0,1)$, then at the final point $\mu(z-C)=-1\ne0$, violating the state Law.
By contrast, `Idle` has no such additional condition, so it can switch while preserving the common `read`.
Thus, to obtain actual state transport from a path of coefficients, one must explicitly construct maps in each phase satisfying the transport condition formalized in the next section.

**Example 8.15 (Recovering a repair formula from admissibility rules and evaluation conditions).**
Fix a base commutative ring $k$ and let $R$ be any $k$-algebra.
Fix the single ledger $D=R$, external inputs, the observation `read` $p(B,C)=B+C$, and the named coordinates of the ambient carriers of `Idle` and `Busy`.
Since the comparison $p$ goes from the states of each phase to the single ledger, we use the target-fixed fiber of Construction 8.8 with $\partial=t$ and $a=D$.
All comparisons on the fixed part are taken to be the identity on these coordinates and on the single ledger.

Next, enlarge the admissibility rule to construct candidates carrying $\delta,\mu,\rho$ as independent named parameters.
Keep the same formulas as in Example 8.14 for `begin`, `apply` in both phases, `read`, and the word translations.
Let the modifiable declarations be the amount subtracted from $C$ by `finish` and the state Law of `Busy`.
Allow the rule that takes the subtracted amount to be an affine combination of the current value $C$ and the captured value $z$, retaining its coefficient $\rho$:

```math
\mathrm{finish}_{\rho}(B,C,z)
 =\bigl(B+\mu z,\ C-\mu((1-\rho)C+\rho z)\bigr).
```

Computing the difference in `read` induced by `finish` gives $g_\rho=\mu(1-\rho)(z-C)$.
Define the `Busy` states to be the solution set of the state Law $g_\rho=0$ generated from this original formula.
In this way, the state Law is also reflected in the actual carrier of the candidate and varies in lockstep with the formula for `finish`.
Read this carrier and these operations over all algebras, transporting parameters along ring homomorphisms.

Substituting the primitive operations into $g_\rho$ and the `read` difference gives

```math
\mathrm{begin}^*g_\rho=0,\qquad
(\mathrm{apply}^{\mathrm{Busy}}_u)^*g_\rho
 =g_\rho-\mu\delta(1-\rho)u,\qquad
p\,\mathrm{finish}_\rho-p=g_\rho.
```

Hence if $\mu\delta(1-\rho)=0$, then all operations preserve the designated states, `apply` increases `read` by $u$, and `begin` and `finish` preserve `read`.
By Theorem 7.2, every permitted path therefore produces the same observation as the corresponding operation word in the single ledger.
Conversely, for all `apply` operations to close on `Busy`, the state Law must hold after applying $\mathrm{apply}^{\mathrm{Busy}}_1$ to the state $(0,0,0)$ obtained from `begin`.
Its residual is $-\mu\delta(1-\rho)$, so this coefficient must vanish (the same expression is also the `read` difference when composing `begin`, `apply`, and `finish` as primitive expressions).
Thus the necessary and sufficient condition for closure of operations and preservation of all words is obtained directly from the original formulas.

All candidates for the declared parameterized rule are represented by the affine scheme

```math
Z=\mathrm{Spec}\,k[\delta,\mu,\rho]/(\mu\delta(1-\rho)).
```

From a point of the scheme, the parameters, state Law, all operations, the comparison $p$, and the word translations are reconstructed by the formulas above, and reading off the named parameters from a candidate returns the original point.
Since the only comparison fixing the coordinates and parameters is the identity, all comparisons for this problem are recovered as well.
(If one chose a problem that forgets the parameters, one would separately need to add comparisons between candidates giving the same operation formulas; for example, at $\mu=0$ the value of $\rho$ cannot be read off from the formula for `finish`, so retaining the named parameters plays an essential role here.)

Now take the evaluation $v:Z\to E=\mathbb A^2_k$, $v=(\delta,\mu)$, and choose the subfunctor $V=\mathbb G_m^2\hookrightarrow E$.
This imposes the condition that both $\delta$ and $\mu$ be units in every algebra, which is natural with respect to change of coefficients.
Computing the coordinate ring of all solutions of this constrained change family yields

```math
k[\delta^{\pm1},\mu^{\pm1},\rho]/(\mu\delta(1-\rho))
 \cong k[\delta^{\pm1},\mu^{\pm1}],\qquad \rho=1
```

(multiplying by inverses to derive $1-\rho=0$ and substituting $\rho=1$ are mutually inverse).
Hence all solutions are represented by $\mathbb G_m^2$, and the resulting repair formula is

```math
\mathrm{finish}_{1}(B,C,z)=(B+\mu z,C-\mu z).
```

Simultaneously, $g_1=0$ becomes an identity, so the `Busy` carrier expands to all of $R^3$.
Both the change in the state Law and the actual formula for `finish` have been recovered simultaneously from the same solution.
Because substitution of formulas and inverses of units commute with ring homomorphisms, this recovery is natural in changes of coefficients.

For comparison, consider the admissibility rule that keeps the old `Busy` Law $\mu(z-C)=0$ fixed.
In that case, even if `finish` is modified, closure of `apply` after `begin` still requires $\mu\delta=0$, so making both coefficients invertible turns the coordinate ring into the zero ring and the solution scheme becomes empty.
On the other hand, over the old legal coefficients $\mu\delta=0$, there is an inclusion map from the old `Busy` into $R^3$; since $\mu z=\mu C$ by the old Law, the old `finish` and $\mathrm{finish}_1$ agree on that inclusion, and `begin`, `apply`, and `read` are given by the same formulas.
Thus it becomes completely clear, under the same fixed data, which new solutions are opened by allowing the state Law to vary, and by which map the existing legal states and operations are recovered.

## 8.5 State Transport and Lifting of Operation Domains

When there is a semantic morphism $h:X_1\to X_0$ from a post-change object $X_1$ to a pre-change object $X_0$, a map $m:D\to X_1$ satisfying $h\circ m=\iota_D$ on an admissible subset of old states $\iota_D:D\hookrightarrow X_0$ is a state transport.
In this section we prove observation preservation for all operation words after transport and composition of two-stage transports, and establish the fiber of all transports together with its naturality under changes of coefficients and changes of presentation.

**Theorem 8.16 (All operation words after transport and composition).**
The following is written sort by sort for state sorts. Letting $u$ be the sort map of the translation, in the multi-sorted case one uses $h_s:X_{1,s}\to X_{0,u(s)}$, $D_s\subseteq X_{0,u(s)}$, $m_s:D_s\to X_{1,s}$, and $h_sm_s=\iota_{D_s}$. For a word $w:s\to t$, one uses $m_s$ at the source and the observations $o_{1,t},o_{0,u(t)}$ at the target, and imposes the inclusion condition for composite transports sort by sort. Each phase of Examples 8.14–8.15 is included in this notation as its own state sort.
Suppose that a semantic morphism $h:X_1\to X_0$ satisfies the hypotheses of Theorem 7.2 for a translation $\tau$ sending operation words of $X_1$ to operation words of $X_0$ and for observations.
If a subset of transportable states $\iota_D:D\hookrightarrow X_0$ and a map $m:D\to X_1$ satisfy

**Equation (8.3)**

```math
h\circ m=\iota_D,
```

then for every $x\in D$ and every finite word $w$ such that $w_1(m(x))$ is defined,

```math
o_1(w_1(m(x)))=o_0(\tau(w)_0(x))
```

holds, and the operation word on the right-hand side is also defined.
To execute a specified operation word on the old side after transport as well, one specifies a lift $w$ of that word along the translation together with the domain condition $m(x)\in\mathrm{Dom}_{X_1}(w)$.
In particular, when domain reflection holds for generating operations, this domain condition follows automatically from executability of the translated word on the old side.

Furthermore, given two-stage semantic morphisms $h_{01}:X_1\to X_0$, $h_{12}:X_2\to X_1$ and transports $m_{01}:D_0\to X_1$, $m_{12}:D_1\to X_2$ satisfying the intermediate image inclusion $m_{01}(D_0)\subseteq D_1$, the composite $m_{12}\circ m_{01}$ is a transport along the composite semantic morphism $h_{01}h_{12}$, and the corresponding word translation is the composite of the two translations.

**Proof.**
Applying Theorem 7.2 to the state $m(x)$, $\tau(w)_0(h(m(x)))$ is defined, and by Equation (8.3),
$h(w_1(m(x)))=\tau(w)_0(h(m(x)))=\tau(w)_0(x)$.
Applying the observation $o_0$ to both sides and using commutation with observations $o_1=o_0h$ yields the desired equation.
Forward preservation of executability and domain reflection also follow immediately from Theorem 7.2.

For two-stage transports, the inclusion $m_{01}(D_0)\subseteq D_1$ ensures that the composite $m_{12}\circ m_{01}$ is defined, and
$h_{01}h_{12}m_{12}m_{01}=h_{01}m_{01}=\iota_{D_0}$.
Operation preservation for the composite semantic morphism $h_{01}h_{12}$ is given by Theorem 7.7, and the same observation calculation applies verbatim. $\square$

Note that in problems requiring the transport $m$ itself to preserve operations, the corresponding commutation equations must be imposed separately.
A general transport satisfying only Equation (8.3) is sharply distinguished from a representative choice preserving all operations (a preserving section), which is studied in detail in Chapter 9.

**Construction 8.17 (The fiber of all transports and naturality).**
For a fixed semantic morphism $h:X_1\to X_0$ and subset $\iota_D:D\hookrightarrow X_0$, the fiber of all transports along them is given by

```math
\mathrm{Tr}(h,D)=
\mathrm{Map}(D,X_1)\mathbin{\times_{\mathrm{Map}(D,X_0)}}\{\iota_D\},
\qquad m\longmapsto hm.
```

When lifting of operation domains, admissibility rules, or evaluation conditions are required, the corresponding conditions are imposed on this fiber.
This object is nothing other than the completion of a commutative triangle in Theorem 8.12 with the base $D\to X_0$ and the edge $X_1\to X_0$ fixed and the remaining edge $m:D\to X_1$ sought (using the category of maps of state sets, and imposing additional structure-preservation equations if needed).

When the fixed data $(X_0,X_1,D,h,\iota_D)$ are also allowed to vary, a comparison morphism is a tuple of isomorphisms $a_i:X_i\xrightarrow{\sim}X_i'$ ($i=0,1$) and $b:D\xrightarrow{\sim}D'$ satisfying
$h'a_1=a_0h$, $\iota_{D'}b=a_0\iota_D$, and $m'b=a_1m$.
This defines the groupoid of all transports and comparison morphisms.

**Proposition 8.18 (The family of all transports and naturality of comparisons).**
Let $X_0,X_1,D$ be state functors on commutative $k$-algebras, $\iota_D:D\hookrightarrow X_0$ a subfunctor, and $h:X_1\to X_0$ a natural map.
Define a transport over a $k$-algebra $S$ to be a natural map $m:D\to X_1$ over all $S$-algebras satisfying $hm=\iota_D$.
Then all transports and the natural comparison morphisms of Construction 8.17 form a family of groupoids along changes of coefficients.
Operation-word preservation and composition of two-stage transports in Theorem 8.16 also commute with this change of coefficients, and are natural with respect to declaration restrictions retaining states, words, domains, translations, and preservation equations.
Furthermore, any change of presentation recovering the objects and all morphisms of the category of state maps completely recovers all transports and all comparison morphisms.

**Proof.**
We first check change of coefficients and transport along isomorphisms of fixed data.
Along a ring homomorphism $S\to S'$, we restrict all data over $S$-algebras to $S'$-algebras.
The equation $hm=\iota_D$, domain inclusions, and the three comparison commutation equations are all the same equations over each algebra and are therefore preserved by restriction, and identities and composition of restrictions are simply functor identities and composition.
Transport of a transport $m$ along isomorphisms $a_i,b$ of the fixed data is given by $m'=a_1mb^{-1}$, which satisfies

```math
h'm'=h'a_1mb^{-1}=a_0hmb^{-1}
 =a_0\iota_Db^{-1}=\iota_{D'}.
```

The inverse isomorphisms return the original transport, and composition of comparisons matches composition of the formulas. Since coefficient restriction commutes with these products, inverses, and equations, we obtain a family of groupoids of objects and all comparison morphisms.

Next we check two-stage transports and declaration restrictions.
The composite $m_{12}m_{01}$ of two-stage transports remains the same composite after coefficient restriction, the domain inclusion of the intermediate image is preserved over each algebra, and the observation equation of Theorem 8.16 is preserved componentwise as the same equation.
Under declaration restriction, the carriers and maps of retained state sorts are unchanged and the words, domains, and preservation equations are retained, so the same equations are read. Coefficient restriction and declaration restriction commute on all retained components.

Finally, we prove recovery under changes of presentation.
Under a change of presentation, both fixed edges of the commutative triangle and the remaining edge $m$ are all evaluated and recovered.
Applying the equivalence of diagram completions in Theorem 8.12 to the category of state maps recovers both the equation $hm=\iota_D$ and all comparison morphisms mutually (together with any given domain or operation-word conditions, which are transported along).
Here, the fact that the recovery functor recovers all morphisms is what enables recovering all transports without imposing additional operation-preservation conditions on $m$ itself. $\square$

The constrained change family $\mathcal F_{a,H,V}$, the trivializations $\alpha$ of fixed diagrams, and all comparison morphisms constructed in this chapter serve as the foundational data handed to Part IV, which studies assembly of local changes and repairs.

**Problem 8.19 (Comparison with repair actions).**
Construct concrete repairs from primitive operations for a specified fixed part and modifiable scope, and determine to which constrained fiber of the completion groupoid of this chapter they correspond.
Construct not only the repair of objects, but also re-identifications preserving Equation (8.2) and naturality of evaluation and recovery.
When the projection kernel is commutative and satisfies the setup of Chapter 11, Proposition 11.5a constructs an equivalence between the repair groupoid and the constrained change family from primitive group actions, and Theorem 22.5 provides its local reconstruction and naturality of evaluation and recovery. The remaining task is to construct the same correspondence from primitive operations for noncommutative kernels and nonlinear repair actions that fall outside those hypotheses.

[Previous Chapter: Semantics-Preserving Changes and Composition](../ch07-semantic-changes-and-composition/) ·
[Part III](../) · [Next Chapter: Quotients, Symmetry, and Lifts](../ch09-quotients-symmetry-and-lifts/)
