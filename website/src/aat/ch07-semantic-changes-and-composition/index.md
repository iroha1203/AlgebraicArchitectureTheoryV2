---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 7: Semantics-Preserving Changes and Composition — AAT Monograph"
heading: "Chapter 7: Semantics-Preserving Changes and Composition"
eyebrow: "Part III · Chapter 7"
abstract: "Constructs the groupoid and simplicial nerve of all semantics-preserving morphisms across fixed theories, theory interpretations, changes of coefficients, and context restrictions, recovers them via mixed interpretations of comparison presentations, and represents linear polynomial change families as affine schemes and action groupoids."
description: "Chapter 7 of the AAT Monograph: semantics-preserving morphisms, operation-word translation, comparison presentations, the nerve of composable changes, and affine/groupoid representations."
order: 109
llmsLabel: "AAT Ch. 7: Semantic Changes and Composition"
sourcePath: "docs/aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md"
---

A change from one realization to another is described by a pair consisting of a state map and a translation of operations.
Both a map that forgets auxiliary state and a translation that splits a single operation into multiple stages are objects of the same notion of semantics-preserving change.
In this chapter, we collect all semantics-preserving morphisms and construct their comparisons, composition, and variation along changes of coefficients and context restrictions.
Furthermore, for realization modes in which state morphisms can be recovered from coordinates, we represent the totality of changes geometrically as affine schemes and action groupoids.

## 7.1 Morphisms Preserving Operations and Observations

First, building on the semantic categories introduced in Chapters 2 and 4, we set up a unified framework that handles both changes over a fixed theory and changes accompanied by a theory interpretation.

**Setup 7.1 (Semantic categories for changes).**
Specify a base commutative ring $k$, a $k$-algebra $R$, a theory $\mathbb T$, and a realization mode $\sigma$.
We specify the semantic categories in which changes are taken, together with the conditions on admissible changes of coefficients, theory interpretations, and declaration restrictions, as follows.

- **Fixed theory and change of coefficients.**
  When the theory is fixed, we use the category $\mathcal A_{\mathbb T,\sigma}(U,R)$ of [Definition 4.1](../ch04-coefficient-realizations/).
  When varying coefficients, we take a realization mode in which, for every ring homomorphism $b:R\to R'$, the change-of-coefficients functor $B_b$ preserves objects, all morphisms, and Laws, and moreover the comparison isomorphisms $B_{\mathrm{id}}\cong\mathrm{Id}$ and $B_cB_b\cong B_{cb}$ satisfy the unit and associativity coherence conditions.

- **Variation of theories and pullbacks.**
  When varying theories, we fix a small category $\mathbf T_\sigma$ of admissible theories and interpretations.
  For each interpretation $u:\mathbb T\to\mathbb T'$, the pullback is a functor
  $u^*:\mathcal A_{\mathbb T',\sigma}(R)\to\mathcal A_{\mathbb T,\sigma}(R)$
  acting not only on objects but on all morphisms, and depending only on interpretations identified up to mutual derivability.
  We further specify natural isomorphisms

  ```math
  \eta_{\mathbb T}:\mathrm{Id}\xrightarrow{\sim}\mathrm{id}_{\mathbb T}^*,\qquad
  \kappa_{u,v}:u^*v^*\xrightarrow{\sim}(vu)^*,\qquad
  \chi_{b,u}:B_bu^*\xrightarrow{\sim}u^*B_b
  ```

  where $\eta,\kappa$ satisfy the triangle and pentagon coherence conditions, and $\chi$ commutes with the unit and composition comparison isomorphisms for theory interpretations and for ring homomorphisms respectively.
  These are conditions imposed on the realization mode. In what follows we use expressions identified via the comparison isomorphisms, displaying $\kappa$ explicitly where needed.

- **Carriers and evaluation of primitive structures.**
  In realization modes where comparison presentations are used, we specify for each object its carriers $X_s(A)$ and admissible carrier maps, and give morphisms directly as families of maps satisfying the preservation conditions for primitive structures.
  For pullbacks, we specify the identification $X_s(u^*B)=X_{u(s)}(B)$, defining its primitive operations and quantities by evaluating the translated terms, and its relations and domains by interpreting the translated formulas.
  Fixed observation and parameter sorts are preserved, and the pullback of a morphism is given by $X_s(u^*b)=b_{u(s)}$.
  Under this identification, the morphism conditions for $A\to u^*B$ are required to coincide exactly with the six types of preservation equations in Construction 7.5 together with the identity condition on fixed sorts.
  Moreover, the carrier components of $\eta$ and $\kappa$ are identity maps, realizing the agreement of evaluations of primitive structures under unit and composite translations.
  Consequently, if the carrier maps of $h:A\to u^*B$ and $k:B\to v^*C$ are written $H_s$ and $K_t$, then the carrier component of $\kappa_{u,v,C}\circ u^*k\circ h$ is $K_{u(s)}H_s$.
  These evaluations and carrier identifications are required to commute with declaration restriction, and to agree under change of coefficients via $\chi_{b,u}$.

- **Families of declaration contexts and restriction.**
  A declaration context in the total category is not a subset of a single presentation, but a family of contexts $\boldsymbol U=(U_{\mathbb T})$, one for the presentation of each theory.
  For each morphism in $\mathbf T_\sigma$, we fix in advance a representative equipped with the translation data and derivations of Definition 1.9. The derivation trees used for identifying representatives, for units, and for compositions are also fixed along with this family of representatives.
  For each admissible interpretation $u:\mathbb T\to\mathbb T'$, we include in $U_{\mathbb T'}$ the supports of the translations of all retained sorts, operations, relations, domains, and quantities.
  In addition, we retain all declarations and mandatory Laws appearing in the totality derivations $\top\vdash\mathrm{Def}_{\tau_f}$ for retained total operations and quantities, in the two-way domain-agreement derivations $\delta_p\dashv\vdash\mathrm{Def}_{\tau_p}$ for retained partial operations, and in the derivations of the translations of retained mandatory Laws.
  Likewise, for the derivations used in representative identifications, units, and compositions, we retain all declarations and mandatory Laws appearing in the derivation trees relevant to retained declarations.
  By this condition, $u$ defines an interpretation $u_{\boldsymbol U}$ between the restricted theories, and the identifications and compositions of interpretations remain valid after restriction.
  For this fixed family of representatives and derivation trees, we order the context families satisfying these conditions by componentwise inclusion and denote the resulting category by $\mathrm{Ctx}(\mathbf T_\sigma)$.
  The admissible interpretation index $u$ is retained after restriction.
  When dealing with a single fixed interpretation, we use a context pair $(U_0,U_1)$ satisfying the same conditions.

  Declaration restriction takes the carriers of each retained sort and the retained primitive maps as they are, and is required to commute with theory pullback and change of coefficients coherently with the comparison isomorphisms above.
  We denote the total category by $\mathcal A_{\mathrm{tot}}(\boldsymbol U,R)$ and the fixed-theory category by $\mathcal A_{\mathbb T,\sigma}(U,R)$, abbreviating either as $\mathcal A$ once one has been specified.

- **Verification in the main realization modes.**
  In the set realization mode, [Theorem 2.4 and Construction 2.5](../ch02-models-and-morphisms/) provide all of the above conditions. The carrier of a pullback is simply the set of the target sort of the translation, and writing out the conditions for a structure-preserving map yields the preservation equations of Construction 7.5. The unit and composition comparisons are identity maps on the same sets.
  In the copying mode, terms, positive formulas, and derivations on locally split presentations are evaluated in the native models. Over the same open cover the pullback is again locally split, and every sheaf morphism can be pulled back by preservation of positive formulas. The commutation of change of coefficients with the interpretation of each formula is given by the calculation of Theorem 4.12, and the same componentwise substitution preserves units and compositions.
  In the tensor mode, when we allow interpretations preserving tensor-expression types, the pure-tensor calculation of Construction 4.8 and Proposition 4.10 gives the comparison between pullback and change of coefficients. Applying three stages of change in any order acts identically on pure tensors.
  Change of coefficients and coherence conditions for the polynomial mode will be constructed below in Proposition 7.9.
  In the copying mode the carriers are sheaves of the target sort; in the tensor and polynomial modes they are modules of the target sort. Because we allow all structure-preserving sheaf morphisms and all structure-preserving linear maps respectively, the admissible map families satisfying the six preservation equations give all morphisms.
  In all cases, theory pullback merely reindexes carriers and translates only the primitive structure, so the comparisons for identity and composite translations are the identity on carriers. Local evaluation in the copying mode, type-preserving substitution in the tensor mode, and substitution at universal inputs in the polynomial mode each guarantee agreement of primitive structures under these comparisons.

- **Morphisms with fixed theory and with varying theory.**
  A morphism $h:A\to B$ over a fixed theory is a family of maps between the carriers of each sort satisfying the commutation equations for total operations and quantities, preservation of relations, preservation of domains of partial operations, and commutation on those domains.
  For a fixed observation-value sort $O_s$, we impose $o_{B,s}h_s=o_{A,s}$.
  The case where morphisms on fixed declarations are required to be identities is also included in the semantic categories with fixed data of Chapter 2.

  A morphism accompanied by a theory change is given by a pair consisting of an interpretation $u$ and a state morphism $h$:

  ```math
  (u,h):(\mathbb T,A)\longrightarrow(\mathbb T',B),
  \qquad h:A\longrightarrow u^*B
  ```

  where $u$ carries the translations of sorts, operation terms, relations, and domains, together with derivations of Laws.
  Relations and domains are translated using positive formulas from Chapter 1. By [Theorem 2.4](../ch02-models-and-morphisms/), this gives the action of $u^*$ not only on objects but on all structure-preserving morphisms.
  Given a subsequent morphism $(v,k):(\mathbb T',B)\to(\mathbb T'',C)$, the identity morphism is $(\mathrm{id},\eta_A)$ and composition is defined by
  $(v,k)(u,h)=(vu,\kappa_{u,v,C}\circ u^*k\circ h)$.
  For strict pullbacks of sets, $\eta$ and $\kappa$ are identities, reducing to the formula of Construction 2.5.
  When observations are fixed, the observation-value sort is also fixed by the translation.

As a concrete example, consider a realization on the state space $X\times Z$ with operations $(x,z)\mapsto(T_e(x),L_e(x,z))$ and observation $o(x,z)=o_X(x)$.
The projection onto the first component, $h(x,z)=x$, is a semantics-preserving morphism preserving all operations and observations.
If $X$ is nonempty and $Z$ has two distinct elements, then $h$ is not injective.
Such non-injective morphisms are treated on an equal footing as objects of the families of changes constructed below.

## 7.2 Translation of Operation Words and Partial Operations

Once the preservation and domain conditions hold for each generating operation, preservation and agreement of observations follow for all operation words obtained by composing them finitely many times.
Moreover, when dealing with partial operations, it is necessary to distinguish clearly between forward preservation of domains and domain reflection.

**Theorem 7.2 (Preservation of all translated operation words).**
Let $A,B$ be realizations with typed named unary operations and observations, and suppose we are given a sort correspondence $s\mapsto u(s)$ and, for each generating operation $e:s\to t$, a finite-word translation $\tau(e):u(s)\rightsquigarrow u(t)$.
Translation to the empty word is allowed, and we extend $\tau$ to all finite words by $\tau(\varnothing_s)=\varnothing_{u(s)}$ and $\tau(e_m\cdots e_1)=\tau(e_m)\cdots\tau(e_1)$.
Suppose that a family of state maps $h_s:X_s(A)\to X_{u(s)}(B)$ satisfies, for every generating operation $e:s\to t$ and every sort $s$,

**Equation (7.1)**

```math
\begin{aligned}
h_s(D_e^A)&\subseteq\mathrm{Dom}_B(\tau(e)),\\
h_t(e_A(x))&=\tau(e)_B(h_s(x))\quad(x\in D_e^A),\\
o_{B,u(s)}h_s&=o_{A,s}
\end{aligned}
```

(for a total operation, read $D_e^A=X_s(A)$).
Then, for every typed finite word $w:s\rightsquigarrow t$ and every $x\in\mathrm{Dom}_A(w)$,

```math
\begin{aligned}
h_s(x)&\in\mathrm{Dom}_B(\tau(w)),\\
h_t(w_A(x))&=\tau(w)_B(h_s(x)),\\
o_{B,u(t)}(\tau(w)_B(h_s(x)))&=o_{A,t}(w_A(x))
\end{aligned}
```

hold. Furthermore, if the domain reflection condition $D_e^A=h_s^{-1}\mathrm{Dom}_B(\tau(e))$ holds for every generating operation, then $\mathrm{Dom}_A(w)=h_s^{-1}\mathrm{Dom}_B(\tau(w))$ holds for every typed finite word $w$.

**Proof.**
We proceed by induction on the length of the operation word $w$.

First, for the empty word $w=\varnothing_s$, both $w_A$ and $\tau(w)_B$ are identity maps.
Hence the domains and images trivially agree, and the third equation is precisely the third equation of Equation (7.1) (commutation with observation).

Next, assume the claim holds for a word $w$, and take a state $x\in\mathrm{Dom}_A(ew)$ on which the generating operation $e$ can be executed after $w$.
By the induction hypothesis, $h_s(x)\in\mathrm{Dom}_B(\tau(w))$ and $\tau(w)_B(h_s(x))=h(w_A(x))$.
Since $w_A(x)\in D_e^A$, the first equation of Equation (7.1) implies that $\tau(e)$ is executable at the intermediate state $h(w_A(x))$, and hence $h_s(x)\in\mathrm{Dom}_B(\tau(ew))$.
Applying the second equation of Equation (7.1) to this intermediate state yields $h(e_A(w_A(x)))=\tau(e)_B(\tau(w)_B(h_s(x)))=\tau(ew)_B(h_s(x))$.
Applying the commutation with observation $o_{B,u(t)}h_t=o_{A,t}$ at the target sort gives the third equation.

Finally, assume that domain reflection holds for every generating operation.
The inclusion $\mathrm{Dom}_A(ew)\subseteq h_s^{-1}\mathrm{Dom}_B(\tau(ew))$ has already been established by forward preservation.
Conversely, suppose $h_s(x)\in\mathrm{Dom}_B(\tau(ew))$. Then first $h_s(x)\in\mathrm{Dom}_B(\tau(w))$, so by the induction hypothesis $x\in\mathrm{Dom}_A(w)$ and the intermediate state $w_A(x)$ is defined.
Then $h(w_A(x))=\tau(w)_B(h_s(x))\in\mathrm{Dom}_B(\tau(e))$, so the reflection condition for the generating operation $e$ implies $w_A(x)\in D_e^A$, and therefore $x\in\mathrm{Dom}_A(ew)$.
This establishes both inclusions. $\square$

For word translations arising from a theory interpretation $u$, the agreement of evaluations from Theorem 2.4 applies.
For general terms with multi-argument operations and parameters, one uses induction on the syntax tree from [Theorem 1.8](../ch01-atoms-laws-theories/).
When external parameters are fixed, the state map on those sorts is taken to be the identity map.
Note that forward preservation of domains and domain reflection are kept distinct as separate hypotheses.

**Example 7.3 (Ledgers, empty words, and intermediate reads).**
Over an arbitrary commutative ring $R$, define the single ledger with state $D=R$, operation $\mathrm{apply}_u(x)=x+u$, and observation $\mathrm{read}(x)=x$.
On the other hand, define the split ledger with state $B\oplus C=R^2$, projection $p$, and operations

```math
\begin{aligned}
p(B,C)&=B+C,\\
\mathrm{apply}_u(B,C)&=(B+\lambda u,C+(1-\lambda)u),\\
\mathrm{compact}_t(B,C)&=(B+\mu t,C-\mu t)
\end{aligned}
```

with the sorts of the parameters $u,t$ fixed.
Translating `apply` to `apply` of the single ledger and `compact` to the empty word, we have $p\,\mathrm{apply}_u=p+u$ and $p\,\mathrm{compact}_t=p$.
Taking `read` of the split ledger to be $p$, Equation (7.1) is satisfied, so Theorem 7.2 applies to all finite words.
The operation translation goes from the theory of the split ledger to that of the single ledger, and $p$ is a non-injective semantic morphism with kernel generated by $(1,-1)$ over any nonzero ring.

Next, consider a language that splits `apply` into two stages `writeB` and `writeC` and also allows a `read` in between.
For $R=\mathbb Q$, $\lambda=1/2$, and $u=2$, the intermediate published value is $x+1$, whereas the values observed before and after a single atomic `apply` are only $x$ and $x+2$.
Thus, the word translation at completion points contains no counterpart for the intermediate `read`.
To obtain a semantic morphism for the refined language, one must explicitly declare the intermediate phase and its observation and re-impose Equation (7.1).

## 7.3 The Functor of All Changes and Comparison Presentations

Here we introduce the groupoid $\mathcal C$ of changes whose objects are the semantics-preserving morphisms themselves.
We then construct a comparison presentation by adjoining state-morphism symbols and preservation equations to the original two primitive presentations, and prove that its mixed interpretations recover all objects and comparison morphisms of $\mathcal C$ without omission.

**Construction 7.4 (All changes and their comparisons).**
From the semantic category $\mathcal A(U,R)$ of Setup 7.1, define the maximal subgroupoid of objects and isomorphisms and the groupoid of changes respectively by

```math
\mathcal M(U,R)=\mathcal A(U,R)^{\simeq},\qquad
\mathcal C(U,R)=\mathrm{Fun}([1],\mathcal A(U,R))^{\simeq}.
```

An object of $\mathcal C$ is an arbitrary semantics-preserving morphism $h:A\to B$, and a morphism (comparison morphism) from $h$ to $h'$ is a pair of isomorphisms $(a:A\xrightarrow{\sim}A',\ b:B\xrightarrow{\sim}B')$ satisfying $bh=h'a$.
We denote the source and target functors by $s,t:\mathcal C\to\mathcal M$.
Change of coefficients and context restriction act componentwise on each vertex and edge of the diagram.
Since their unit and composition comparisons agree componentwise with the comparison isomorphisms of the semantic category $\mathcal A$, $\mathcal C$ is also a pseudofunctor.

**Construction 7.5 (Comparison presentation from primitive declarations).**
Fix a realization mode $\sigma$ as in Setup 7.1, primitive presentations $\mathcal P_0,\mathcal P_1$, and a theory interpretation $u$.
Declarations of the two presentations are distinguished by indices $0$ and $1$, except that fixed observation-value sorts, fixed external parameter sorts, and their fixed structures are shared rather than duplicated.
For each variable sort $s$, adjoin a map symbol $H_s:s_0\to u(s)_1$, while for fixed sorts we take $H_s$ to be the identity.
We further impose the following preservation equations:

```math
\begin{aligned}
H_t f_0(\boldsymbol x)&=\tau_f{}_1(H_{\boldsymbol s}\boldsymbol x),\\
r_0(\boldsymbol x)&\ \Longrightarrow\ u(r)_1(H_{\boldsymbol s}\boldsymbol x),\\
D_p^0(\boldsymbol x)&\ \Longrightarrow\ u(D_p)_1(H_{\boldsymbol s}\boldsymbol x),\\
D_p^0(\boldsymbol x)&\ \Longrightarrow\
 H_t p_0(\boldsymbol x)=\tau_p{}_1(H_{\boldsymbol s}\boldsymbol x),\\
H_r q_0(\boldsymbol x)&=u(q)_1(H_{\boldsymbol s}\boldsymbol x),\\
o_{1,u(s)}H_s&=o_{0,s}.
\end{aligned}
```

Here the fifth equation expresses preservation of a quantity $q_0$ with value sort $r$, read with $H_r=\mathrm{id}$ when that value sort is fixed.
For a partial quantity, we also impose forward preservation of its domain and read the fifth equation on that domain.
Equations between partial terms are interpreted via the value graphs of Chapter 1.
Since agreement between the translated domain and the definedness of the translated term is included in the derivations of the theory interpretation $u$, the right-hand side of the fourth equation is guaranteed to be defined on those inputs.

We denote the resulting comparison presentation by $\mathcal P_{01,u}$, and define its **mixed interpretations** as follows:

- On the $0$-side and $1$-side declaration groups, we independently impose the object conditions and Laws of mode $\sigma$.
- To each map symbol $H_s$, we assign any map between carriers permitted by mode $\sigma$ and impose the preservation equations above. Concretely, for sets these are read as equations for all inputs; for sheaves as commutative diagrams and factorizations of relations and domains into subsheaves; and for modules as commutation equations for the designated linear maps.
- A comparison morphism between mixed interpretations is a pair of structural isomorphisms on the two endpoints commuting with all $H_s$.

We denote this groupoid by $\mathrm{Cmp}_\sigma(\mathcal P_0,\mathcal P_1;u)$.
In a mixed interpretation, we do not require $H_s$ to be generated by existing terms, nor to split locally over a cover common with both endpoints.
In this sense, it is sharply distinguished from the model notion obtained by applying the ordinary mode $\sigma$ wholesale to the extended signature.

For restricting the comparison presentation by a context pair $(U_0,U_1)$, in addition to the support and derivation-tree conditions of Setup 7.1, we retain $H_s$ for all retained $0$-side sorts and all of the above preservation equations corresponding to retained primitive declarations.
In particular, we retain in $U_1$ all declarations and mandatory Laws appearing in the derivation trees proving totality of retained total operations/quantities and domain agreement of retained partial operations. This ensures that all conditions of Definition 1.9 remain valid after restriction and that the right-hand sides of the preservation equations can be evaluated using the same translated terms.
Shared sorts and their fixed conditions are also retained.
Note that this is not merely taking an arbitrary dependency-closed subset of $\mathcal P_{01,u}$.

**Theorem 7.6 (Presentation and recovery of the full morphism set).**
Under Setup 7.1 and Construction 7.5, the groupoid $\mathrm{Cmp}_\sigma(\mathcal P_0,\mathcal P_1;u)$ is equivalent to the groupoid of independent $\sigma$-models $A,B$ together with all semantic morphisms $h:A\to u^*B$.
In particular, when both endpoints are strictly fixed and comparisons are restricted to identities, the fiber coincides with the entire morphism set $\mathrm{Hom}(A,u^*B)$.
Furthermore, mixed interpretations that also include translation indices and comparisons by theory isomorphisms are equivalent to the change groupoid $\mathcal C$ of the total category.
These equivalences are pseudonatural with respect to the context restrictions of Construction 7.5 and the changes of coefficients of Setup 7.1.

**Proof.**
We first prove the statement for a fixed interpretation $u$.
From a mixed interpretation, read off the carriers and primitive structures on the $0$-side and $1$-side, and set $h_s$ to be the interpretation of $H_s$.
By the object conditions and Laws on both sides, $A$ and $B$ are $\sigma$-models, and the six adjoined preservation equations are precisely the preservation conditions for operations, relations, domains, quantities, and observations in mode $\sigma$.
By the carrier identification and evaluation conditions of Setup 7.1, this family of maps uniquely determines a semantic morphism $h:A\to u^*B$.
Conversely, given independent $\sigma$-models $A,B$ and a semantic morphism $h:A\to u^*B$, substituting their carriers and maps into each declaration satisfies all preservation equations by the definition of a semantic morphism.
These two correspondences return the carriers, operations, and maps verbatim.
Since the commutation condition for a comparison isomorphism is $(u^*b)h=h'a$, all comparison pairs are also uniquely recovered in both directions, and identities and compositions match componentwise.
When both endpoints are strictly fixed, only the identity comparison pair remains, so the fiber is the entire morphism set.

Next, we treat the total category. Here the interpretation $u:\mathbb T_0\to\mathbb T_1$ itself is included in the object data.
A comparison morphism between $(u,h)$ and $(u',h')$ consists of theory isomorphisms $\alpha:\mathbb T_0\cong\mathbb T'_0$, $\beta:\mathbb T_1\cong\mathbb T'_1$ and state isomorphisms $a:A\cong\alpha^*A'$, $b:B\cong\beta^*B'$ satisfying

```math
\beta u=u'\alpha,\qquad
\kappa_{u,\beta,B'}(u^*b)h
 =\kappa_{\alpha,u',B'}(\alpha^*h')a.
```

Both sides have the same codomain $(\beta u)^*B'$.
This equation is precisely the commutative-square condition in the total category; conversely, decomposing any commutative square in the total category into its two theory components and two state components recovers the data above.
Composition of comparisons matches composition in the total category, and the coherence conditions for $\kappa$ ensure that the same commutation equation holds again.
Thus all objects and comparison morphisms, including translation indices, are mutually recovered.
Note that derivation trees are used to identify interpretations, and a specific choice of derivation tree is not included as additional object data.

Finally, we verify pseudonaturality with respect to context restriction and change of coefficients.
Under context restriction, the retained carriers and maps are unchanged and all required translations and preservation equations are kept, so evaluating then restricting yields the exact same models and morphisms as restricting then evaluating.
Under change of coefficients along a ring homomorphism $\ell:R\to R'$, a state morphism $h$ is sent to the composite
$B_\ell A\xrightarrow{B_\ell h}B_\ell u^*B\xrightarrow{\chi_{\ell,u}}u^*B_\ell B$,
and transporting each declaration of the mixed interpretation yields the same expression.
Both endpoints of a comparison morphism are transported by $B_\ell a, B_\ell b$ together with the required $\chi$, and naturality of $\chi$ preserves commutative squares.
The two comparison isomorphisms for the identity and for two-stage changes of coefficients agree on each declaration by the coherence conditions of Setup 7.1, and commuting with context restriction yields the same comparison isomorphisms on all retained components.
This establishes pseudonaturality and its coherence on objects and all comparison morphisms. $\square$

## 7.4 Identities, Composition, and the Nerve

Generalizing the groupoid $\mathcal C$ of single changes, we consider all composable chains of $n$ changes.
The following theorem guarantees that these families of chains are described by 2-fiber products and that inserting identities and composing adjacent morphisms form a simplicial nerve structure.

**Theorem 7.7 (Composable changes and the nerve).**
For each $n\ge0$, set $N_n=\mathrm{Fun}([n],\mathcal A)^{\simeq}$.
Then $N_0=\mathcal M$, $N_1=\mathcal C$, and for every $n\ge2$ there is a natural equivalence

**Equation (7.2)**

```math
N_n\simeq
\underbrace{\mathcal C\mathbin{\times^{(2)}_{t,\mathcal M,s}}\cdots
\mathbin{\times^{(2)}_{t,\mathcal M,s}}\mathcal C}_{n\text{ factors}}.
```

The maps inserting identity morphisms and composing adjacent edges satisfy the unit and associativity laws, and under Setup 7.1 composition of mixed interpretations coincides with composition in the semantic category.
Moreover, this equivalence and all face and degeneracy maps are pseudonatural with respect to the changes of coefficients and context-family restrictions of Setup 7.1.

**Proof.**
We first write out the 2-fiber product on the right-hand side of Equation (7.2) explicitly.
Its objects are tuples consisting of a sequence of morphisms $f_i:A_{i-1}\to B_i$ ($1\le i\le n$) and connecting isomorphisms $\theta_i:B_i\xrightarrow{\sim}A_i$ ($1\le i<n$).
Its morphisms are sequences of commuting isomorphism pairs for each $f_i$ such that adjacent pairs also commute with $\theta_i$.
From such an object, we construct a chain of length $n$ in $N_n$:

```math
A_0\xrightarrow{f_1}B_1
\xrightarrow{f_2\theta_1}B_2\longrightarrow\cdots
\xrightarrow{f_n\theta_{n-1}}B_n.
```

Conversely, from a chain of length $n$, we form an object of the right-hand side by taking all connecting isomorphisms to be identities.
The round-trip starting from a chain is strictly the identity.
On the other hand, for the round-trip starting from a general object of the right-hand side, the isomorphisms $\theta_i$ between each source $A_i$ and the preceding target $B_i$ give a natural isomorphism, which commutes with all edges by the commutation equations for comparisons.
A morphism between two chains is uniquely determined by vertexwise isomorphisms satisfying the edge commutation equations, and a comparison morphism on the right-hand side reduces to the same conditions.
Hence these two functors are mutually quasi-inverse, yielding the equivalence of Equation (7.2).

Next, we verify the simplicial structure.
Face maps omitting an interior vertex are defined by composing the two adjacent morphisms, face maps omitting an endpoint by forgetting the corresponding end edge, and degeneracy maps by inserting an identity morphism.
Omitting two interior vertices among three edges in either order yields the same composite by associativity in the category.
Inserting an identity and then composing returns the original morphism by the unit laws, and operations at separated vertices commute.
Thus all simplicial identities hold.

We next check agreement with composition on the comparison-presentation side.
On the presentation side, we substitute $H_s=\mathrm{id}$ for the identity morphism and $H_s'=K_{u(s)}H_s$ for composition (for a fixed theory, $u(s)=s$, so $H_s'=K_sH_s$).
The commutation equation for an operation becomes $KHf=K\tau(f)H=\tau'(\tau(f))KH$, and preservation of relations and domains follows by applying the two preservation conditions in succession.
When theories vary, the composition formula is $\kappa_{u,v}\circ u^*k\circ h$. By the evaluation conditions of Setup 7.1, its carrier component is precisely $K_{u(s)}H_s$, and the carrier component of the identity morphism $\eta_A$ is the identity map. Naturality and the pentagon coherence condition for $\kappa$ give compatibility of these identifications with triple composition.
The readout of Theorem 7.6 returns this exact composition map.

Finally, we verify pseudonaturality.
Let $F$ denote a change-of-coefficients or declaration-restriction functor. Since $F(f_{i+1}\theta_i)=F(f_{i+1})F(\theta_i)$ and $F(\mathrm{id})=\mathrm{id}$, reconstruction of chains, all comparison morphisms, face maps, and degeneracy maps commute with $F$.
The comparison isomorphism for a two-stage change of coefficients is the natural isomorphism placing the realization mode's comparison isomorphism at each vertex of the chain, and commutation with each edge follows from its naturality.
The three-stage comparison isomorphism agrees at each vertex with the pentagon coherence of Setup 7.1.
Mixing in declaration restrictions produces the same diagrams on the retained components, yielding the desired pseudonaturality. $\square$

Note that the edges $f_i$ forming $N_n$ need not be invertible.
Invertibility is required only of the comparison morphisms (isomorphisms) between chains.
For instance, a chain whose edge is the projection of Example 7.3 is an object of $N_1$.
This distinction allows us to preserve simultaneously the isomorphism classification of objects and the compositional structure of all changes (including non-invertible ones).

## 7.5 Conditions for Geometric Representation and Recovery of Original Changes

For the morphism sets and change groupoids constructed so far in the general semantic-category framework, finite realization modes consisting of polynomial operations and linear state morphisms admit concrete representations by affine schemes and action groupoids.
Below, we first establish the affine representation of linear state morphisms with fixed endpoints, and then construct the representation of polynomial families including changes of basis and coefficient descent.

**Theorem 7.8 (Affine representation of linear state morphisms).**
Let $R$ be a commutative ring, with finitely many sorts and a fixed translation $u$, and suppose the carriers of the endpoint models $A,B$ are finite free modules $R^{m_s}$ and $R^{n_t}$ respectively.
Let the carriers of fixed observation-value sorts be $R^{k_s}$ and those of fixed external parameter sorts be specified finite free modules, with state comparisons on those sorts taken to be the identity.
Total operations, quantities, and observations are given by polynomials in finitely many variables, and Laws and preservation equations are read as equations of natural maps over all $R$-algebras.
For state comparisons, we permit natural maps that are linear over every $R$-algebra.
In this realization mode without relations or partial operations, the functor of all semantic morphisms is represented by the affine scheme

```math
\mathrm{Hom}_{u}(A,B)=\mathrm{Spec}\,R[z_{s,ij}]/I_{A,B,u}.
```

Here, for each variable sort $s$, the matrix $Z_s=(z_{s,ij})$ is an $n_{u(s)}\times m_s$ matrix; for shared fixed sorts, $Z_s$ is the identity matrix; and $I_{A,B,u}$ is the ideal generated by all monomial coefficients in every output component of

```math
Z_t f_A(\boldsymbol x)-\tau_f{}_B(Z_{\boldsymbol s}\boldsymbol x),
\qquad o_B(Z_sx)-o_A(x).
```

If the families of primitive operations, observations, and preservation equations are finite, this is a finitely presented affine scheme.

**Proof.**
Over any $R$-algebra $S$, consider a linear natural map $h_T:T^{m_s}\to T^{n_{u(s)}}$ defined for all $S$-algebras $T$.
Arranging the images of the standard basis under $h_S$ determines a matrix $H_s$; by naturality, $h_T$ is the scalar extension of this matrix for every $T$, and by linearity its value on every input is uniquely determined.
Conversely, any matrix $H_s$ defines such a linear natural map.

Next, evaluating the preservation equations at the universal input $\boldsymbol x$ over the polynomial ring $S[\boldsymbol x]$ shows that the preservation equations hold over all $S$-algebras if and only if all monomial coefficients of the residual polynomials vanish (the converse is immediate by substitution).
By [Lemma B.2](../appendix-b-coefficients-and-descent/), tuples of matrices satisfying this condition correspond bijectively to $R$-algebra homomorphisms from the quotient ring $R[z_{s,ij}]/I_{A,B,u}$ to $S$.
Since reading out the matrices and evaluating the map symbols are mutually inverse, the entire morphism set of Theorem 7.6 is completely recovered.
Moreover, sending coefficients along a ring homomorphism commutes with monomial expansion, so this correspondence is natural in $S$. $\square$

Next, we allow both endpoint models themselves to vary via polynomial coefficients and construct the family of changes incorporating basis changes and descent of locally free carriers.

**Proposition 7.9 (Charts, basis changes, and coefficient descent for polynomial families).**
Fix finitely many sorts, finitely many total operations, quantities, and observations, finitely many polynomial Laws, and a type-preserving translation $u$.
Take each carrier to be a finite locally free module of specified rank, and assign a total-degree bound $d_f$ to each primitive map $f$.
Comparisons on shared fixed sorts and fixed data are taken to be the identity.
Operations are given as polynomials on each trivialization, and state morphisms are required to be linear.
In this realization mode, the following four properties hold:

1. The totality of changes with chosen bases at both endpoints is represented by a finitely presented affine scheme whose variables are the monomial coefficients of both endpoints and the entries of the state matrices.
2. Changes of basis $G_s,F_t$ at both endpoints define the same right action as in Chapter 6, sending state matrices to $H_s\mapsto F_{u(s)}^{-1}H_sG_s$. This action groupoid preserves all comparisons between endpoints equipped with bases.
3. With respect to Zariski and fppf covers, objects and all linear state morphisms descend. Consequently, all changes with finite locally free carriers and all their comparisons are recovered.
4. Change of coefficients, the context restrictions of Construction 7.5, and substitution of type-preserving polynomial terms are compatible. When restricting to a subfamily with degree bounds, one uses translations preserving those degree bounds.

**Proof.**
We prove the four claims in order.

**Proof of 1.**
Expand each operation $f$ on free carriers in input variables $\boldsymbol x$ as $\sum_{|\nu|\le d_f}c_{f,i,\nu}\boldsymbol x^\nu$.
Form the polynomial ring in all coefficients of both endpoints and all entries of the state matrices, and quotient by all residual coefficients obtained by substituting these expansions into the Laws and preservation equations and expanding.
For fixed primitive maps, impose the equations setting the corresponding coefficients equal to the specified values.
By evaluation at generic elements in polynomial rings and substitution at arbitrary elements, holding over all algebras is equivalent to the vanishing of all residual coefficients.
Reconstructing all primitive maps and state morphisms from a point of the scheme and reading off the coefficients again returns the original point, proving 1.

**Proof of 2.**
Form new bases by multiplying the old bases on the right by invertible matrices $G,F$.
Then the new coordinates of primitive operations and state morphisms are given by

```math
f_A'(\boldsymbol x)=G_t^{-1}f_A(G_{\boldsymbol s}\boldsymbol x),\qquad
g_B'(\boldsymbol y)=F_w^{-1}g_B(F_{\boldsymbol r}\boldsymbol y),\qquad
H_s'=F_{u(s)}^{-1}H_sG_s,
```

where $g_B$ is any primitive operation $\boldsymbol r\to w$ on the $1$-side, and matrices on fixed sorts are read as identity matrices.
By induction on term structure, the basis changes appearing inside the translation $\tau_f$ cancel pairwise, so the preservation residual $r$ transforms as $r'(\boldsymbol x)=F_{u(t)}^{-1}r(G_{\boldsymbol s}\boldsymbol x)$.
The inverse basis change has the same form, so vanishing of all coefficients is equivalent before and after the change.
Two successive basis changes correspond to matrix multiplication $(G,F)(G',F')$, defining a right action.
An arrow of the action gives a structural isomorphism with $(G^{-1},F^{-1})$ at the two endpoints, and conversely any pair of endpoint isomorphisms has a unique pair of invertible matrices.
This establishes recovery of all comparisons in 2.

**Proof of 3.**
For general finite locally free carriers, let $E$ be the direct sum of the input carriers of an operation and $F$ its output carrier.
Polynomial maps of total degree at most $d$ correspond bijectively to sections of the module sheaf

```math
F\otimes\bigoplus_{i=0}^{d}\mathrm{Sym}^i(E^\vee).
```

Indeed, over a local trivialization, a basis of the right-hand side consists of pairs of an output basis element and an input monomial; evaluating a section as a polynomial and reading coefficients from generic elements are mutually inverse.
Under a change of trivialization, the linear substitution above induces the same action on both sides, so this correspondence glues over an open cover.
This is the coefficient module used when passing from multilinear operations to polynomial operations.

Now, by [Lemmas B.4 and B.5](../appendix-b-coefficients-and-descent/), carriers and all linear maps over a cover descend.
Since duals, finite direct sums, and finite symmetric powers are compatible with basis constructions for finite locally free modules, compatible sections of the coefficient module above also descend uniquely by Lemma B.4, and hence all primitive polynomial maps descend.
Laws and preservation equations for state morphisms descend by applying faithful flatness to the residual coefficients over trivializations.
For local comparisons with inverses, the inverses also descend and are mutually inverse by uniqueness.
This proves 3. The totality of changes without chosen bases is obtained by applying this descent to the action groupoid of the charts.

**Proof of 4.**
Sending coefficients and matrix entries along any ring homomorphism preserves all formulas for sums, products, substitutions, and inverse matrices.
In the locally free case as well, the coefficient module built from duals and symmetric powers commutes with pullback.
Identity and two-stage changes of coefficients apply the corresponding ring homomorphisms to each coefficient, and three-stage coherence reduces to the same composition of ring homomorphisms.
Context restriction simply extracts the retained coefficients, and term substitution is polynomial composition itself.
Thus 4 follows. We call this construction the **polynomial realization mode**, and use it below as a mode satisfying the conditions of Setup 7.1. $\square$

When multiple translation indices $u$ are permitted, those indices are also retained as part of the object data.
If a fixed discrete index set is used, we take the family of presentations indexed by it; if isomorphisms between indices are also allowed, we include the comparisons of Section 7.3.
Note that a coproduct of schemes also includes points that choose different indices on different clopen pieces of a test scheme, so when comparing with a functor that specifies a single translation globally, one must state explicitly whether such local choices are allowed.

Below, we give three concrete examples illustrating the choice of morphism class, the difference between mixed interpretations and the ordinary copying mode, the morphism set of an infinite protocol, and non-invertible forgetting for lenses.

**Example 7.10 (Classes of morphisms and local presentations).**
Among all self-maps of the bare set $\mathbb Z$, there are nonlinear maps such as $x\mapsto x^2$.
By contrast, when we declare a module structure and take only linear morphisms, endomorphisms are restricted to $x\mapsto ax$.
The matrix chart of Theorem 7.8 represents the entire morphism set of the latter class.
Moreover, over $\mathbb F_p$, the polynomial $x^p-x$ vanishes at every point of the base field, yet is nonzero at the input $t$ in $\mathbb F_p[t]$.
The framework that extracts coefficients using equations of natural maps over all algebras cleanly distinguishes these two.

Furthermore, one can verify concretely that applying the ordinary copying mode to the entire comparison presentation yields a different result from the mixed interpretations of Construction 7.5.
Let $R=\prod_{n\in\mathbb N}\mathbb F_2$, $A=\underline{\mathbb N}_R$, and $B=\underline{\{0,1\}}_R$, with no operations on either side.
Let $e_n$ be the idempotent whose $n$-th component is $1$ and all other components are $0$; then for input $n$, the coefficients $a_{n,1}=e_n$ and $a_{n,0}=1-e_n$ satisfy the condition for the full morphism set of Theorem 4.3.
This gives a sheaf morphism $h:A\to B$ and hence a mixed interpretation in Construction 7.5.
Now pick a maximal ideal $\mathfrak p$ containing the ideal of elements of finite support. In the fiber at $\mathfrak p$, every $e_n$ becomes $0$, so the image of $h$ has cardinality $1$.
On the other hand, on any basic open neighborhood $D(f)$ of $\mathfrak p$, we have $f\notin\mathfrak p$, so $f_m=1$ for some index $m$.
The kernel of evaluation at the $m$-th coordinate also lies in $D(f)$, and in its fiber $h(m)=1$ while $h(n)=0$ for $n\ne m$, so the image has cardinality $2$.
Since the cardinality of the image is invariant under isomorphisms of the endpoints, on no open neighborhood of $\mathfrak p$ is the triple $(A,B,h)$ a constant realization of a single native structure.
That is, requiring both endpoints to split locally is a genuinely different condition from requiring the additional map to split locally over the same open cover.

**Example 7.11 (Full morphism set of an infinite protocol and coefficient sequences).**
Take a commutative ring $R$ and a sequence of coefficients $a=(a_n)_{n\ge0}$.
For each $n\ge0$, place a state sort $X_n=R$ and a globally shared external parameter sort $R$, and define operations by

```math
T_{n,u}(x)=x+u,\qquad d_n^a:X_{n+1}\to X_n,\quad d_n^a(x)=2x+a_n.
```

Take observations to be constant and fix the parameter sort.
The Laws $T_{n,0}=\mathrm{id}$, $T_{n,u+v}=T_{n,u}T_{n,v}$, and $d_n^aT_{n+1,u}=T_{n,2u}d_n^a$ hold by direct computation.
Denote this realization by $A^a$.

Consider a semantic morphism $h=(h_n):A^a\to A^b$.
By preservation of the translations $T_{n,u}$, we must have $h_n(x)=h_n(T_{n,x}(0))=x+c_n$, where $c_n=h_n(0)$.
Commutation with the remaining generating operations $d_n$ is equivalent to

```math
2x+a_n+c_n=2x+2c_{n+1}+b_n
\quad\Longleftrightarrow\quad c_n-2c_{n+1}=b_n-a_n.
```

Conversely, any sequence $(c_n)$ satisfying all these equations preserves all primitive operations.
Hence the entire morphism set corresponds bijectively to all solutions of this system of equations, with the identity morphism given by the zero sequence and composition by componentwise addition of sequences.
Ring homomorphisms send all coefficients directly, and for morphisms natural over all algebras the same sequence is recovered by taking the image of the generic element $0$.
In particular, all changes $A^0\to A^a$ are classified by the equations $c_n-2c_{n+1}=a_n$.
On the finite fragment consisting of state sorts $X_0,\ldots,X_N$ and operations $d_0,\ldots,d_{N-1}$, all finite solutions are obtained by choosing $c_N$ arbitrarily and back-substituting.
In Chapter 13, we compare such solutions on finite fragments with solutions compatible across the entire infinite sequence.

**Example 7.12 (All changes of lenses and non-invertible forgetting).**
For a nonempty fixed view set $V$, consider a product lens on the state space $V\times C$ with operations $\mathrm{get}(v,c)=v$ and $\mathrm{put}((v,c),w)=(w,c)$.
All semantic morphisms to a product lens $V\times C'$ with the same view correspond uniquely to maps $r:C\to C'$ via

```math
h_r(v,c)=(v,r(c)),\qquad r:C\to C'.
```

Indeed, preservation of `get` gives $h(v,c)=(v,r_v(c))$, and preservation of `put` implies $r_w(c)=r_v(c)$ for all $v,w\in V$.
Choosing a reference view yields a common map $r$ independent of $v$. Conversely, any map $r:C\to C'$ preserves both operations, and composition is given by $h_{r'}h_r=h_{r'r}$.
Taking $C=\{0,1\}$ and $C'=\{*\}$, the projection gives a non-injective forgetting change.
In the framework of Construction 7.4 this is an object as well, and a comparison morphism between $r:C\to C'$ and $r':D\to D'$ is a pair of bijections $(a:C\cong D,\ b:C'\cong D')$ of auxiliary sets satisfying $br=r'a$.
Thus not only the entire morphism set, but also all comparison morphisms and compositions are completely recovered from the same data.

**Problem 7.13 (Representation of general realization modes).**
For general realization modes with relations, domains of partial operations, and infinite carriers, construct presentation systems that recover all state morphisms and comparisons from the comparison presentations of Theorem 7.6.
In particular, clarify from what conditions one can derive coordinatization of state morphisms, regularity of primitive evaluations, translation indices, and coefficient descent.
In the copying mode, the presentations preserving finite support per input of [Theorem 4.6](../ch04-coefficient-realizations/) provide a starting point.
Note that the general change groupoid $\mathcal C$, the source and target functors $s,t$, and the nerve have already been constructed without assuming these geometric representability conditions.

[Previous Chapter: Families of Structures and Moduli of Realizations](../ch06-families-and-moduli/) ·
[Part III](../) · [Next Chapter: Constrained Changes and Diagram Completions](../ch08-constrained-changes-and-completions/)
