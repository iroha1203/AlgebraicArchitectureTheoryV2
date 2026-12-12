---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 23: Finite Determination and Minimal Realizations"
heading: "Chapter 23: Finite Determination and Minimal Realizations"
eyebrow: "Part VII · Chapter 23"
abstract: "Investigates finite determination (separation and extension from a single finite reading) and constructs finite algorithms recovering all solutions and comparison morphisms from finite carriers or effective finite matrices. Also analyzes finite-order Artin tests, the impossibility of representing all automorphisms by countable syntax, and the reconstruction of minimal linear realizations over arbitrary commutative rings. Under the reachability and dual observation hypotheses, public words of length at most 2N−1 determine a realization of total rank N up to unique isomorphism."
description: "Finite determination, executable full-solution reconstruction, finite-order Artin tests, countable syntax obstructions, and Hankel reconstruction of minimal linear realizations in AAT."
order: 128
llmsLabel: "AAT Ch. 23: Finite Determination and Minimal Realizations"
sourcePath: "docs/aat/algebraic_geometric_theory/part_7/chapter_23_finite_determination_and_minimal_realizations.md"
---

Even when the whole is recovered by reading all finite tables compatibly, that information cannot always be condensed into a single finite table. In this chapter, we investigate separation and extension by a chosen finite reading, and construct algorithms that recover all solutions from finite carriers or effective finite matrices.
Furthermore, after examining finite-order Artin tests and presentations by countable syntax, we treat minimal realizations with unary linear operations. Under surjectivity of the reachability map and the dual observation map, with total rank $N$, we reconstruct the realization up to unique isomorphism from the Hankel table of public words of length at most $2N-1$.

## 23.1 Finite Determination and Executable Reconstruction

In Chapter 22, we showed reconstruction from "compatible families of all finite tables."
In actual analysis and computation, however, what matters is whether reading a single pre-chosen finite subset $F$ suffices to determine the solution uniquely and ensure that every locally compatible table extends globally (finite determination), and further whether all solutions can be computed in finite time from finite input tables or finite matrices (executable reconstruction).
In this section, we formulate these two as Theorem 23.1 and Theorem 23.2, respectively.

Fix a subset $F$ of primitive readings, and consider the reading map $r_F:Z\to Z_F$ from the global output set $Z$ (with fixed endpoints or candidate types) to the set $Z_F$ of independent locally compatible tables on $F$.
**Separation** means that $r_F$ is injective, and **extension** means that $r_F$ is surjective.
When both hold, we say that the output is **finitely determined** by $F$.
When targeting all morphisms (the entire $\mathrm{Hom}$), we impose this condition for each fixed pair of endpoints; for reconstruction of objects up to isomorphism, we additionally impose object assembly.
Note that finiteness of the number of declarations or vertices and finite encodability of a single value are specified explicitly as distinct conditions.

**Theorem 23.1 (Finite determination via operation graphs).**
Take a small directed graph $G$, a set $K$ of internal states, and a fixed visible graph automorphism $u$.
In the protocol whose states at each vertex $v$ are $\{v\}\times K$ and whose internal state transport along each named edge is the identity map, consider the set of all invertible state changes covering $u$.
Assume here that the internal set $K$ has at least two distinct elements.
For a finite vertex subset $F$, we read all retained edges of the induced subgraph $G[F]$.
For the induced map $j:\pi_0(G[F])\to\pi_0(G)$ between sets of undirected connected components, the following hold:

**Equation (23.1)**

```math
\begin{aligned}
\text{separation}&\iff j\text{ is surjective}
 \iff F\text{ meets every connected component},\\
\text{extension of all compatible tables}&\iff j\text{ is injective}
 \iff \text{any two vertices in }F\text{ connected globally are connected in }G[F].
\end{aligned}
```

Consequently, a finite determining set $F$ exists if and only if the set of connected components $\pi_0(G)$ is finite.

**Proof.**
An invertible state change covering $u$ can be written as $h(v,x)=(u(v),p_v(x))$ using a permutation $p_v\in\mathop{\mathrm{Perm}}\nolimits(K)$ at each vertex $v$.
The commutation equation with an edge $e:v\to w$ is $p_v=p_w$, so the set of all changes is in bijection with the product $\mathop{\mathrm{Perm}}\nolimits(K)^{\pi_0(G)}$.
Similarly, the set of all locally compatible tables on the induced subgraph $G[F]$ is in bijection with $\mathop{\mathrm{Perm}}\nolimits(K)^{\pi_0(G[F])}$, and the reading map $r_F$ is represented by precomposition with the induced map $j:\pi_0(G[F])\to\pi_0(G)$.

We first prove the separation condition.
If $j$ is not surjective and an unobserved global connected component exists, then assigning the identity permutation versus a transposition of two elements on that component alone produces two distinct changes with the same reading.
Conversely, if $j$ is surjective so that every global component meets $F$, then the permutation on each component is uniquely determined by the reading, so separation holds.

Next we prove the extension condition.
If $j$ is not injective and there exist two distinct local components in $G[F]$ mapping to the same global component, then a locally compatible table assigning the identity permutation to one local component and a transposition of two elements to the other cannot extend to a global change.
Conversely, if $j$ is injective, we can extend any locally compatible table by assigning the specified permutation to the global component corresponding to each observed local component and assigning the identity permutation to all remaining unobserved global components.

Finally, if a finite determining set $F$ exists, then $j$ is surjective, whence $|\pi_0(G)|\le|\pi_0(G[F])|\le|F|<\infty$, so $\pi_0(G)$ is finite.
Conversely, if $\pi_0(G)$ is finite, choosing one vertex from each global component forms a set $F$ for which $j$ is bijective, so $F$ is a finite determining set. $\square$

Let us note several hypotheses and limitations of Theorem 23.1.
In the three-vertex path $0-1-2$, taking $F=\{0,2\}$ makes $j$ surjective, so separation holds, but $j$ is not injective, so a local table placing different permutations at the two ends cannot be extended.
Also, if the internal set $K$ is empty or a singleton, the permutation group is trivial and even the empty reading determines everything; thus the nontriviality hypothesis that $K$ has at least two elements is necessary (when the vertex set is empty, the set of components is also empty and both conditions of the theorem hold).
Furthermore, what is read at a single vertex is an entire permutation of $K$, so when $K$ is an infinite set, choosing finitely many vertices does not yield a finite encoding of its values.
Note also that general non-invertible protocol morphisms are recovered from the commutation equations for all generating edges as in Example 22.3, which is distinct from this component-count condition for invertible permutation families.

The consequence for total lenses can also be stated explicitly.
Choose a base view $v_0$ and use the decomposition $X\cong V\times C$ ($C=\mathrm{get}^{-1}(v_0)$) of Example 22.3.
An invertible change fixing views and preserving `get` and `put` is uniquely written as $(v,c)\mapsto(v,p(c))$ for a permutation $p\in\mathop{\mathrm{Perm}}\nolimits(C)$ (indeed, preservation of `put` is equivalent to the internal component being independent of $v$).
Hence reading the entire internal map once at the base view determines all changes.
This is simply the case where the identity-internal-transport protocol with views as vertices and `put` as edges has a single component; in a protocol that restricts updates to occur only within multiple view components, one returns to the component-count condition of Theorem 23.1.
Here too, sampling finitely many points of the base fiber $C$ does not in general determine the entire internal map.

Next, we show that under finite carriers and finite matrix presentations, all objects and all comparison morphisms of constrained changes, diagram completions, and repairs can be completely reconstructed by finite computation.

**Theorem 23.2 (Exact reconstruction of all solutions from finite tables).**
First, we finitely specify the types of candidates.
Each type fixes a theory, sort correspondence, translation of operation terms, and shape of candidate records, and permitted comparisons between types are specified as pairs of actual theory isomorphisms satisfying the equations of Chapter 7.
As input we take a finite groupoid $\mathcal T$ whose types and all comparisons between them can be finitely enumerated and in which equality, identities, inverses, and composition as theory interpretations are computable (when fixing a single theory and translation and allowing only comparisons covering the identity on it, one may take $\mathcal T$ to be a one-object trivial groupoid).
Here $\mathcal T$ is an input specifying theoretical types, not an input giving semantic models or their solutions in advance.

The finite-carrier algorithm takes as input a native problem at specified coefficients. For each type, we give the following finite inputs:

- Finitely many sorts and enumerated finite carriers, together with finitely many primitive operations, relations, domains, and Laws.
- A diagram presentation $J$ consisting of finitely many vertices, generating edges, and relations, together with a finite-vertex, finite-generating-edge presentation of the fixed subcategory $K_{\mathrm{fix}}$ and its specification into $J$ (finite generation of $K_{\mathrm{fix}}$ is not inferred from the finite presentation of $J$, but specified explicitly and separately).
- Finite parameter sets and witness sets for candidates, a finite table of the fixed diagram $d$ or fixed endpoint $a$, and the fixed identification conditions.
- Primitive admissibility conditions and evaluation conditions that halt and return truth values on candidate tables.
- For comparison candidates as well, a halting decision procedure taking two records, a type comparison, component bijections, and finite witness correspondences, and deciding the comparison admissibility condition of $H$ and compatibility of parameters and witnesses (these comparison conditions are assumed to satisfy the groupoid conditions of Definition 8.1, and type comparisons appearing in identifications of the fixed diagram are also included in $\mathcal T$).

Within this specified range of types and carriers, all objects, all comparison morphisms, and composition of constrained changes and diagram completions can be generated by finite computation.
For carriers with different names having the same finite cardinalities, representatives and all comparison morphisms are recovered via transport along those bijections.
The output is either a finite table of all solutions, or non-existence certificate data by which one can verify that every candidate fails.

Moreover, for repair families represented by finite matrices over an effective field, a particular solution, free variables, and all re-identifications—or a linear infeasibility certificate—can be generated by finite computation.

**Construction and proof: Finite carriers.**
We first enumerate and test object candidates.
Enumerate all types in the groupoid $\mathcal T$, retaining in the record the translation of operation terms specified for each type.
Enumerate all function tables matching the type of each total operation, all subsets for each relation and domain, all domains and function tables on them for each partial operation, all function tables for each state morphism, and all values of each parameter and witness.
For fixed identifications, for each permitted type comparison we use all component bijections and their inverses, testing both the map and its inverse for preservation of primitive operations, relations, domains, and observations along the corresponding type comparison.
For each candidate thus obtained, we sequentially test primitive Laws (scanning all tuples over the finite carriers for quantifiers), preservation equations, generating relations of the diagram, fixing conditions, admissibility conditions, and evaluation conditions, retaining those that pass.

Next we enumerate and test comparison morphisms.
For every pair of passing candidates, enumerate all comparisons in $\mathcal T$ and all component bijections covering those theory isomorphisms.
Run the same primitive structure-preservation tests on both each component map and its inverse, and further using the type comparison tables and evaluations of operation terms, test the commutation equations of theory components from Chapter 7, the commutation equations of state components for records, all generating edges, and fixed identifications, the comparison admissibility condition of $H$, and the correspondences of parameters and choice witnesses.
In particular, for the compatibility condition $\alpha'\partial\gamma=\alpha$ of fixed identifications, we test not only the state component but also the theory-component equation $\alpha'_{\mathrm{th}}\partial\gamma_{\mathrm{th}}=\alpha_{\mathrm{th}}$ using composition and equality testing in $\mathcal T$.
For a fixed diagram, we test the same equations at each vertex and generating edge of $K_{\mathrm{fix}}$, extending naturality to all morphisms of $K_{\mathrm{fix}}$.
Identities and composition of comparisons are computed from the type comparison table and composition of component bijections.
Preservation of generating edges and relations implies preservation of all morphisms and all relations of the diagram presentation; by the bidirectional preservation tests, the surviving comparisons are actual structure isomorphisms, and inverses and composites satisfy the same tests.

Let us verify the necessity of bidirectional testing and additional tests through concrete examples.
The unique bijection from a model on a one-element carrier where a relation $r$ is empty to a model where $r$ is the whole carrier preserves $r$ forward but not backward, and is therefore eliminated from comparison candidates by the bidirectional test above (the same bidirectional test is used for domains of partial operations).
Also, when two-state records are equipped with choice witnesses $0$ and $1$, the identity state map fails witness correspondence and is not a comparison between the two records.
Furthermore, a theory isomorphism swapping two one-element sorts is eliminated if it violates the theory-component equation of the fixed identification, even when the state component is the identity.
The additional tests above distinguish all of these accurately.

We check correctness and termination.
Any actual solution having the specified carriers themselves possesses a type index, operation-term translation, and actual tables, so it necessarily appears in the enumeration and survives by satisfying the same equations.
Even when only carrier names differ, transporting all structures, fixed data, and witnesses along bijections in each sort produces a representative in the enumeration, and this transport and its inverse also identify all morphisms (the entire $\mathrm{Hom}$) between the original fixed endpoints.
Conversely, every surviving table becomes an actual solution by the same reconstruction as Theorem 22.2.
Original comparison isomorphisms satisfy bidirectional preservation and therefore always survive; surviving comparisons are actual isomorphisms by the tests; and because all components were enumerated, all morphisms are recovered in both directions.
Since the algorithm enumerates finite products of finite sets and each test halts, the entire algorithm necessarily halts.
When no solution exists, recording the code of every candidate together with the test it failed allows one to verify by re-testing that all candidates have been ruled out (when a decision uses an evaluator, that halting evaluation itself is retained in re-executable form).

**Construction and proof: Finite matrices.**
Apply Gaussian elimination to Equation (21.1); if solvable, return all corrections in the form $h=h_0+\sum_i t_i z_i$ using a particular solution $h_0$ and a basis $(z_i)$ of $\ker D_S$.
Extracting the unique basis coordinates of $h-h_0$ from an actual solution and substituting back give a bidirectional correspondence.
For all re-identifications, compute a basis of $C_S^0$ from the fixed-part and forbidden-edge conditions, and retain its action $h\mapsto h+d^0b$ together with $\ker d^0$.
Applying Proposition 21.2 to this action groupoid recovers all actual repairs, automorphisms, and compositions.
If infeasible, return a row vector $\psi$ satisfying $\psi D_S=0,\ \psi r(v)\ne0$ from the record of elementary row operations.
Because each pivot strictly decreases the number of remaining rows or columns, the algorithm necessarily halts.
Note that when the base field is infinite, rather than returning a finite set enumerating all solutions, the algorithm returns this exact presentation via free variables. $\square$

For the algorithm of Theorem 23.2 to work, finite bounds on candidate theories, translations of operation terms, type comparisons, carriers, diagram shapes, and witnesses, together with effective decision procedures, are indispensable.
For example, in the Law-free theory with one sort and one unary operation $f$, the interpretations $f\mapsto f^n$ ($n\ge0$) yield infinitely many theory interpretations.
All of these produce the same state table on a one-element carrier, yet on the successor operation on the natural numbers we have $f^n(0)=n$, so distinct powers are not identical as theory interpretations.
Collapsing this family into a single state table loses the operation-term translation information of the change.
Similarly, in problems simultaneously searching change paths of arbitrary length or carriers of arbitrary size, finiteness of the candidate space is not obtained.
Likewise, finite determination in Theorem 23.1 leads to an executable algorithm only once value representations and solving methods are specified.

## 23.2 All Finite Fragments, Finite-Order Tests, and Global Recovery

Next, we contrast "reconstruction from compatible families of all finite fragments" with "determination by a single finite fragment or finite-order tests" through concrete examples, and establish exact conditions for finite Artin tests on polynomial relations as well as their limitations for infinite presentations.

First, we compare compatible families of all finite fragments against a single finite fragment using two examples.
If we cover the declarations of an infinite protocol by a system of finite subtheories while retaining the full carrier of each sort, total operations, domains, and the full support of Laws and preservation equations, then Theorem 13.2 recovers all objects and all morphisms.
In the protocol $c_n-2c_{n+1}=a_n$ of Chapter 13 as well, the entire compatible family yields all changes.
In contrast, merely having individual solutions at each finite stage does not guarantee the existence of a mutually compatible global solution, as shown by the specified $\lim^1$ class of that chapter.

On the other hand, taking the edgeless vertex set $\mathbb N$ and internal set $K=\{0,1\}$ in Theorem 23.1 with visible automorphism fixed to $u=1$, the set of all changes is the product $\{0,1\}^{\mathbb N}$ choosing identity or swap at each vertex.
Every family of Boolean strings compatible on all finite subsets returns to a unique global change, yet no matter which finite subset one chooses, a component outside it can be varied freely, so not even separation holds for any single finite subset (and in Theorem 23.1 as well, since the number of connected components is infinite, no finite determining set exists).

Furthermore, when using finite graph tables of values, the totality condition is indispensable.
For example, for a function on the carrier $\mathbb N$, the family of tables on each finite square $\{0,\ldots,n\}^2$ setting the graph to true precisely when "$i\ge1$ and $j=i$" is compatible under inclusion.
Each finite table is realized as the restriction of the total function $f_n(0)=n+1,\ f_n(i)=i\ (i\ge1)$, yet in the limit combining all tables, $0$ has no output.
Construction 22.1 explicitly imposes the existence of an output for every input, thereby excluding such degenerate families.
Similarly, one cannot conclude global finite support from a sequence that is $1$ on each finite subset.

Next, for auxiliary definitions and additional Laws expressed by polynomials, we establish conditions under which lifting tests to local Artin algebras of finite order alone suffice to conclude global agreement.

**Proposition 23.3 (Degree bound from primitive formulas and finite Artin tests).**
Over a field $k$, take finitely many observation variables $z_1,\ldots,z_d$, triangular polynomial auxiliary definitions $y_i=F_i(z,y_{<i})$, and finitely many additional polynomial Laws.
We treat the case where existing relations are also included in these triangular auxiliary definitions so that after sequential elimination the observation coordinate ring is the free polynomial ring $k[z]$. Let $f_1(z),\ldots,f_m(z)$ be the residual polynomials obtained by sequentially substituting the auxiliary variables, and compute a degree bound $B$ for them from the addition, multiplication, and substitution structure of the primitive formulas.
Fix a valid $k$-valued basepoint $a$, and set the local ring $A=k[z]_{\mathfrak m_a}$ and residual ideal $J=(f_1,\ldots,f_m)A$.

Then, the condition that for every local Artin $k$-algebra $(R,\mathfrak n)$ (with $R/\mathfrak n=k,\ \mathfrak n^{r+1}=0$), every based lift of the observations extends uniquely to the auxiliary definitions and additional Laws is equivalent to the ideal inclusion

**Equation (23.2)**

```math
J\subseteq\mathfrak m_a^{\,r+1}.
```

In particular, if this test holds at order $r=B$, then $J=0$, and the comparison via auxiliary definitions recovers all objects and all morphisms over every $k$-algebra (here objects are the values of these quantities and morphisms are equalities of fixed values).

**Proof.**
Because the auxiliary definitions are triangular, once the values of the observation variables $z$ are fixed, the values of $y_i$ are sequentially and uniquely determined, leaving only the vanishing of the residuals $f_j(z)=0$ ($j=1,\ldots,m$).
A based lift of the observations is a local $k$-algebra homomorphism $A\to R$ annihilating $\mathfrak m_a^{r+1}$; if Equation (23.2) holds, then this homomorphism also annihilates all $f_j$, giving existence and uniqueness of the extension.
Conversely, assume extension holds for all test algebras, and apply it to the universal quotient $R=A/\mathfrak m_a^{r+1}$.
$R$ is a local Artin $k$-algebra spanned by monomials of degree at most $r$ in finitely many variables, and since the canonical map $A\to R$ factors through $A/J$, we obtain $J\subseteq\mathfrak m_a^{r+1}$, i.e., Equation (23.2).

Next we show the global consequence from the degree bound $B$.
The degree bound is computed syntactically while sequentially substituting the auxiliary definitions, assigning $0$ to constants, $1$ to variables, the maximum of bounds to sums, and the sum of bounds to products.
Since cancellation of terms only lowers degree, the resulting $B$ is at least the total degree of each residual $f_j(z)$.
Expanding a nonzero polynomial in $z=a+w$, its lowest nonzero homogeneous degree is at most its total degree, and localizing by a denominator with nonzero constant term does not change this lowest degree.
Hence no nonzero residual of degree at most $B$ can belong to $\mathfrak m_a^{B+1}$.
Therefore, if Equation (23.2) holds at $r=B$, every $f_j$ is the zero polynomial and $J=0$ follows.
Then sequential substitution of auxiliary definitions and forgetting them are mutually inverse over every $k$-algebra, and all comparisons are recovered as equalities. $\square$

What is used in the finite test of Proposition 23.3 is not an arbitrarily chosen finite set of sample points, but all local Artin algebras of a specified nilpotency order (or the single universal quotient $A/\mathfrak m_a^{r+1}$ appearing in the proof).
Moreover, the degree bound $B$ is computed after triangularly eliminating existing relations contained in coefficient variables or Laws to reduce to residuals on the free observation-variable ring $k[z]$.
For example, over the existing relation $y=x^N$, the additional equation $y=0$ looks linear on the surface, but after elimination it becomes $x^N=0$, so one cannot conclude that test order $1$ suffices.

**Example 23.4 (First failure order and specified lifts).**
Take auxiliary definitions $y_1=t^2,\ y_{i+1}=y_i^2$ and additional Law $y_h=0$; then the residual after elimination is $t^{2^h}$.
At basepoint $0$, all tests with $r<2^h$ pass, whereas at $r=2^h$ the map $t\mapsto\epsilon\in k[\epsilon]/(\epsilon^{2^h+1})$ exhibits failure.

In general, if $J\subseteq\mathfrak m^\nu$ and $J\not\subseteq\mathfrak m^{\nu+1}$ for some integer $\nu\ge1$, then the specified canonical observation lift along the square-zero extension $A/\mathfrak m^{\nu+1}\to A/\mathfrak m^\nu$ has a nonzero residual map $J/J^2\to\mathfrak m^\nu/\mathfrak m^{\nu+1}$ (this map is well-defined because $J^2\subseteq\mathfrak m^{2\nu}\subseteq\mathfrak m^{\nu+1}$).
This is the residual for a fixed ambient lift as in Chapter 12, and does not mean that no lift exists if the specified observation is changed to a different value.

**Example 23.5 (Distinct realizations agreeing at all finite orders).**
From infinitely many primitive quantities and relations $t_i=t_{i+1}^2$ ($i\ge0$), construct the ring and local ring

```math
B_\infty=\mathop{\mathrm{colim}}_i k[t_i],
\quad t_i\longmapsto t_{i+1}^2,\qquad
\mathfrak m=(t_0,t_1,\ldots),\qquad
A=(B_\infty)_{\mathfrak m}.
```

Since the transition maps are injective, $A$ is an integral domain, and in particular $t_0\ne0$.
Because every generator is the square of the next generator, the maximal ideal satisfies $\mathfrak m A=(\mathfrak m A)^2$.
Given any based local Artin homomorphism $f:A\to R$ with $\mathfrak n_R^N=0$, choose $r$ such that $2^r\ge N$; then for every $i$ we have $f(t_i)=f(t_{i+r})^{2^r}=0$.
Hence all finite-order Artin tests agree completely before and after imposing the additional Law $t_0=0$.

In the quotient ring $A/(t_0)$, however, we have $t_1^2=0$ and yet $t_1\ne0$.
Indeed, to verify non-vanishing, in any finite stage $k[t_j]$ ($j\ge1$) we read $t_1=t_j^{2^{j-1}}$ and $t_0=t_j^{2^j}$; since denominators allowed in the localization have nonzero constant term, the former is never a multiple of the latter.
Therefore the ring after imposing the additional Law has a nonzero nilpotent element and differs from the original integral domain $A$.
Thus agreement of all finite-order tests alone cannot recover this infinite presentation.
By contrast, the reading of Theorem 22.2, which reads all values of primitive quantities, retains $t_0$ and its Law and therefore cleanly distinguishes these two realizations.

## 23.3 Countable Syntax and All Automorphisms

**Proposition 23.6 (Non-existence of a full automorphism presentation from countable syntax).**
Take the sequence of two-point fibers of Section 23.2 as a protocol $X_*$ with visible vertex set $\mathbb N$, internal set $\{0,1\}$ at each vertex, and no edges or additional Laws.
The total state set is $S_{X_*}=\mathbb N\times\{0,1\}$ with observation $o(n,\epsilon)=n$.
Define the group of automorphisms fixing visible vertices by

```math
\mathop{\mathrm{Aut}}\nolimits _{\mathrm{vert}}(X_*)
=\{\sigma:S_{X_*}\xrightarrow{\sim}S_{X_*}\mid o\sigma=o\}.
```

Since there are no edges, this is the full automorphism group preserving the operations and observations of the protocol. This group admits isomorphisms

```math
\mathop{\mathrm{Aut}}\nolimits _{\mathrm{vert}}(X_*)
\cong\prod_{n\in\mathbb N}\mathop{\mathrm{Perm}}\nolimits (\{0,1\})
\cong\{0,1\}^{\mathbb N}.
```

The group operation on the rightmost term is componentwise addition in $\mathbb F_2$. No map from any countable set $D$ into this group is surjective.
In particular, no interpretation whose syntax consists of finite words over a countable alphabet can represent all automorphisms.
Moreover, consider the one-object groupoid with object $X_*$ and morphisms $\mathop{\mathrm{Aut}}\nolimits _{\mathrm{vert}}(X_*)$.
Even when the set $I$ of object names is countable and the morphism syntax $M_{ij}$ for each pair $i,j\in I$ is countable, no typed interpretation

```math
I\ \amalg\ \coprod_{(i,j)\in I^2}M_{ij}
\longrightarrow
\{X_*\}\ \amalg\ \mathop{\mathrm{Aut}}\nolimits _{\mathrm{vert}}(X_*)
```

is surjective, where object names map to the object $X_*$ and each morphism term maps to an automorphism on the right-hand side.

**Proof.**
For each subset $A\subseteq\mathbb N$, construct the map swapping the two points solely on fibers with $n\in A$:

```math
\sigma_A(n,\epsilon)
=(n,\epsilon+\mathbf1_A(n)),
```

where the operation is taken in $\mathbb F_2$. Since there are no edges, operation preservation holds vacuously, and $o\sigma_A(n,\epsilon)=n=o(n,\epsilon)$ preserves the visible-vertex observation.
Each $\sigma_A$ is a self-inverse automorphism, and checking $\sigma_A(n,0)=\sigma_B(n,0)$ for all $n$ yields $A=B$.
Conversely, any automorphism fixing visible vertices is either the identity or the swap on each two-point fiber, and is therefore uniquely of this form.

Enumerate a countable nonempty syntax (repeating if necessary) as $d_0,d_1,\ldots$.
Write their interpretations as $\sigma_{A_0},\sigma_{A_1},\ldots$, and set $A=\{n:n\notin A_n\}$.
Since $\sigma_A$ differs from the $n$-th interpretation $\sigma_{A_n}$ on the $n$-th fiber, it is not the interpretation of any syntactic term.
A map from an empty syntax is also not surjective because the automorphism group contains the identity element.

Words of length $m$ over a countable alphabet are countable, and their countable union over all lengths is countable.
Furthermore, $I^2$ is countable, and pairing with a countable enumeration of each $M_{ij}$ shows that the coproduct $\coprod_{(i,j)\in I^2}M_{ij}$ of morphism syntax is also countable.
The same diagonal argument applies to the interpretation from this coproduct into the automorphism group, and the interpretation of object names does not enlarge the image on morphisms representing automorphisms. Hence the displayed typed interpretation is not surjective either. $\square$

In this example, the entire automorphism group is recovered from the compatible families of all finite readings.
The totality of those compatible families is uncountable, which is distinct from representing the entire group by countably many finite syntactic terms.

## 23.4 Minimal Realizations from Finite Hankel Tables

For unary linear operations, when inputs generate states and public values after operations separate states, carriers and operations can be reconstructed solely from public values on short operation words. This section treats arbitrary commutative rings, using surjectivity and local splitting over test schemes rather than merely matrix ranks over fields.

**Setting 23.7 (Inputs, operations, observations, and word modules).**
Fix a commutative base ring $k$, a finite set of sorts $S_0$, finitely many named unary operations $e:s(e)\to t(e)$, and nonnegative integers $p_s,q_s,n_s$, setting $N=\sum_s n_s\ge1$. A realization over a test $k$-scheme $T$ consists of finite locally free modules $E_s$ of rank $n_s$ and maps

```math
i_s:\mathcal O_T^{p_s}\longrightarrow E_s,\qquad
T_e:E_{s(e)}\longrightarrow E_{t(e)},\qquad
o_s:E_s\longrightarrow\mathcal O_T^{q_s}.
```

The input and output free modules and their standard bases are fixed. Coefficient change in this section means pullback along an arbitrary morphism of test schemes. Isomorphisms are required to commute with these three kinds of maps. Laws may impose equalities of well-typed operation paths, as well as equalities of maps formed from paths, inputs, and observations by composition and finite $k$-linear combinations. The family of Laws is assumed to be a small set, and when it consists of finitely many equations, the Law check below is also finite. A word is a typed path prior to quotienting by Laws, with length $|w|$ and action written $T_w$; the action of the empty word is the identity. In this section, the product $vw$ of words executes $w$ first and then $v$, so that $T_{vw}=T_v\circ T_w$.

For each $r\ge0$ and sort $s$, form the finite free modules

```math
P_{s,r}=\bigoplus_{\substack{w:u\to s\\|w|\le r}}\mathcal O_T^{p_u},
\qquad
Q_{s,r}=\bigoplus_{\substack{v:s\to t\\|v|\le r}}\mathcal O_T^{q_t}.
```

The reachability map $R_{s,r}:P_{s,r}\to E_s$ sends the $(w,a)$ component to $T_wi_u(a)$, and the $v$-component of the observation map $O_{s,r}:E_s\to Q_{s,r}$ is $o_tT_v$. The all-word reachability map is the map from the direct sum over all words to $E_s$, and the all-word dual observation map is the map from the wordwise direct sum of $(\mathcal O_T^{q_t})^\vee$ to $E_s^\vee$. A **minimal realization** in this section means a realization for which both of these maps are surjective in every sort.

**Lemma 23.8 (Reachability and dual observation at word length $N-1$).**
A realization of Setting 23.7 is minimal if and only if $R_{s,N-1}$ and $O_{s,N-1}^\vee$ are surjective for every $s$. This condition is preserved under arbitrary coefficient change and defines an open locus of the realization stack. On this locus, $O_{s,N-1}$ is a locally split injection.

**Proof.**
First, over a field, consider the direct sum $E=\bigoplus_s E_s$ of all carriers, and let $V_r$ be the subspace spanned by states reachable by words of length at most $r$. Each operation can be viewed as an endomorphism of $E$ by extending by zero outside its domain sort. If $V_{r+1}=V_r$, then every operation preserves $V_r$, so the subspace remains unchanged thereafter. Since all words span $E$ and $N\ge1$, we have $\dim V_0\ge1$, and the dimension increases by at least $1$ at each step until reaching the whole space. Hence $V_{N-1}=E$. The converse is clear. For the dual, reverse all arrows and replace inputs by $o_s^\vee$ and operations by $T_e^\vee$, applying the same argument.

Over a general $T$, if the all-word maps are surjective, their pullbacks to the residue field of every point are also surjective. By the field argument above, all residue-field fibers of the cokernels of $R_{s,N-1}$ and $O_{s,N-1}^\vee$ (constructed from finitely many words) vanish. Since these cokernels are finitely generated, they vanish. The local-ring fact used here is proved by observing that if a finitely generated module $M$ satisfies $M/\mathfrak m M=0$, then a vector $x$ of generators satisfies $x=Ax$ with entries of $A$ in $\mathfrak m$, and since $\det(1-A)$ is a unit, $x=0$.

A surjection onto a finite locally free module splits locally. Hence dualizing the surjection $O_{s,N-1}^\vee$ yields a locally split injection $O_{s,N-1}$. Surjectivity of a finite matrix means that its maximal minors generate the unit ideal sheaf, which is an open condition and is preserved under arbitrary coefficient change. $\square$

Injectivity of the observation map alone cannot substitute for surjectivity of its dual. For example, over $\mathbb Z$ with rank $1$, $i=1$, no operations, and $o=2$, observation is injective, yet the image of dual observation is $2\mathbb Z$, which is not surjective; changing coefficients to $\mathbb F_2$ makes observation itself zero.

**Theorem 23.9 (Unique isomorphism from bounded-length public values).**
For two minimal realizations $A,A'$ of the same Setting 23.7, the following are equivalent:

1. There exists an isomorphism $A\cong A'$ preserving inputs, operations, and observations.
2. For all paths $w:u\to t$ with $|w|\le 2N-1$, the public maps $o_tT_wi_u:\mathcal O_T^{p_u}\to\mathcal O_T^{q_t}$ coincide.

This isomorphism is unique, and commutes with arbitrary coefficient changes and gluing on open sets.

**Proof.**
Abbreviate $d=N-1$. Define the finite Hankel maps and the one-operation-shifted maps by

```math
H_s=O_{s,d}R_{s,d}:P_{s,d}\longrightarrow Q_{s,d},\qquad
H_e=O_{t(e),d}T_eR_{s(e),d}:P_{s(e),d}\longrightarrow Q_{t(e),d}.
```

Indexing rows by words $v$ and columns by words $w$, their entries are $oT_{vw}i$ and $oT_{vew}i$, requiring word lengths at most $2d$ and $2d+1$, respectively. Agreement of public values gives $H_s=H'_s$ and $H_e=H'_e$. By injectivity of observation, $\ker R_{s,d}=\ker H_s=\ker R'_{s,d}$. Since reachability maps are surjective, a unique isomorphism $\phi_s:E_s\xrightarrow{\sim}E'_s$ is induced on the common quotient satisfying $\phi_sR_{s,d}=R'_{s,d}$. Moreover, $O'_{s,d}\phi_s=O_{s,d}$.

Taking the empty-word column and row yields preservation of inputs and observations. For operations,

```math
O'_{t(e),d}(\phi_{t(e)}T_e-T'_e\phi_{s(e)})R_{s(e),d}
 =H_e-H'_e=0,
```

and injectivity of observation on the left together with surjectivity of reachability on the right yields preservation of operations. Conversely, if a structure isomorphism exists, induction on word length shows all public values agree. Because any structure-preserving morphism is determined on all states reachable from inputs, the isomorphism is unique. Locally split reachability and observation maps and their kernels commute with arbitrary pullbacks, and local isomorphisms agree on overlaps by uniqueness, so the final claim also follows. $\square$

**Theorem 23.10 (Existence conditions and reconstruction from finite Hankel tables).**
Fix the type of Setting 23.7 without yet giving a realization, and assign a candidate public value $a_w:\mathcal O_T^{p_u}\to\mathcal O_T^{q_t}$ to each path $w:u\to t$ of length at most $2N-1$. Assign a single value to each path, and from this table construct $H_s$ with $(v,w)$-entry $a_{vw}$ and $H_e$ with $(v,w)$-entry $a_{vew}$. Set $d=N-1$. Necessary and sufficient conditions for this table to arise from a minimal realization are the following three:

1. For each $s$, all $(n_s+1)\times(n_s+1)$ minors of $H_s$ vanish, and the $n_s\times n_s$ minors generate the unit ideal sheaf. In rank $0$, this means $H_s=0$.
2. Setting $E_s=\mathop{\mathrm{im}}\nolimits H_s\subseteq Q_{s,d}$ and $K_s=\ker H_s$, for each operation we have $H_e(K_{s(e)})=0$ and $\mathop{\mathrm{im}}\nolimits H_e\subseteq E_{t(e)}$.
3. Substituting the maps $T_e:E_{s(e)}\to E_{t(e)}$ uniquely induced by Condition 2, $i_s$ from the empty-word column, and the projection $o_s$ onto the empty-word row into every equation of the primitive Laws yields valid equalities.

The realization constructed from these conditions is unique up to unique isomorphism and commutes with arbitrary coefficient changes. Conditions 1–3 can be checked as equations and open conditions on charts of invertible minors.

**Construction and proof.**
For a matrix satisfying Condition 1, place an invertible $n_s\times n_s$ submatrix $A$ in the upper left to form a block presentation $\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$. By invertible row and column operations, this transforms into $\mathop{\mathrm{diag}}\nolimits (I_{n_s},D-CA^{-1}B)$. Vanishing of all $(n_s+1)\times(n_s+1)$ minors yields $D-CA^{-1}B=0$. Hence $E_s$ is a local direct summand of $Q_{s,d}$ of rank $n_s$, and the kernel $K_s$ of $P_{s,d}\twoheadrightarrow E_s$ is also a local direct summand. Note that this is an equation over non-reduced $T$, not merely a condition on ranks at residue fields.

By Condition 2, $T_e(H_s c)=H_ec$ takes values in $E_{t(e)}$ independently of the choice of representative $c$. Take the input to be the empty-word column of $H_s$, and the observation to be the projection from $E_s\subseteq Q_{s,d}$ onto the empty-word row. If $|w|<d$, then by the definition using the same public values, column $w$ of $H_e$ equals column $ew$ of $H_{t(e)}$. By induction on word length, $T_wi_u=H_s|_{(w,u)}$ for all $|w|\le d$. Therefore the reconstructed reachability map is precisely the surjection $H_s:P_{s,d}\twoheadrightarrow E_s$.

Similarly, for any row $v$ with $|v|<d$, row $v$ of $H_e$ equals row $ve$ of $H_{s(e)}$. Transporting this equality onto $E_{s(e)}$ via surjectivity of reachability and inducting on word length shows that the reconstructed $O_{s,d}$ agrees with the inclusion $E_s\hookrightarrow Q_{s,d}$. Since this is a locally split injection, dual observation is surjective as well, so the resulting realization is minimal.

Any word of length at most $2d$ splits into two words of length at most $d$, and any word of length $2d+1$ splits into two such words with one operation inserted between them. Hence the equations for $H_s$ and $H_e$ reproduce every given $a_w$. By Condition 3, the primitive Laws also hold. Concretely, checking that the residual of each linear Law vanishes on all generators of the short reachability columns establishes equality on the entire domain; for Laws involving only inputs or outputs, one uses their respective standard bases. Even long words appearing in Laws are evaluated by composing the reconstructed $T_e$, so one is not merely checking Laws that appear in the short public table.

Conversely, in any minimal realization, $H_s=O_{s,d}R_{s,d}$ is a composite of a surjection and a locally split injection and therefore satisfies Condition 1, while $H_e=O_{t(e),d}T_eR_{s(e),d}$ implies Condition 2. The resulting realization is naturally isomorphic to the original one, so Condition 3 also follows. Uniqueness follows from Theorem 23.9.

We also verify algebraicity of the checks. On a chart of Condition 1, $A^{-1}=\mathop{\mathrm{adj}}\nolimits (A)/\det A$ gives explicit local bases for $K_s$ and $E_s$. Condition 2 is the vanishing of $H_e|_{K_s}=0$ on those bases and the vanishing of the composite to the quotient $Q_{t(e),d}/E_{t(e)}$, while Condition 3 consists of entrywise equations among the reconstructed finite matrices. All of these are equations in the localized ring. Since all kernels and images are constructed from the locally split presentation of Condition 1, they commute with arbitrary coefficient changes, and on overlaps they yield the same image submodules and the same induced maps and therefore glue. $\square$

Conditions 2 and 3 are necessary independent checks. Over a nonzero ring, taking rank $1$, two inputs, two outputs, one operation, $H_s=\mathop{\mathrm{diag}}\nolimits (1,0)$, and $H_e=\mathop{\mathrm{diag}}\nolimits (0,1)$, the minor conditions hold, yet $H_e$ neither annihilates $\ker H_s$ nor lands in $\mathop{\mathrm{im}}\nolimits H_s$. Also, with one input, one observation, and one operation, setting $a_{\varnothing}=1,a_e=1$ satisfies both the minor conditions and the shift conditions, yet fails the primitive Law $T_e=0$. Even though the public table has finite length, the original Laws cannot be discarded. The presentation via intrinsic generators in Chapter 6 constructs this family of minimal realizations on Grassmann charts as well.

**Example 23.11 (Sharpness of the word-length bound).**
For any nonzero commutative ring $R$ and $N\ge1$, take one sort $E=R^N$, input $i(1)=e_1$, observation $o(e_j)=\delta_{j,N}$, and one operation, with no additional path Laws. In two realizations, set $T(e_j)=e_{j+1}$ for $j<N$ in both, and at the last basis vector set $T_0(e_N)=0$ and $T_1(e_N)=e_1$. The reachability columns of lengths $0,\ldots,N-1$ form the standard basis, and the observation rows of the same lengths form the dual basis in reverse order, so both realizations are minimal.

```math
oT_0^mi=oT_1^mi=
\begin{cases}1&m=N-1,\\0&0\le m\le2N-2,\ m\ne N-1,\end{cases}
\qquad
oT_0^{2N-1}i=0,\quad oT_1^{2N-1}i=1.
```

Therefore, even though all public values of length at most $2N-2$ agree, the two realizations are not isomorphic, so the uniform word-length bound $2N-1$ of Theorem 23.9 cannot be lowered. Even for $N=1$, the empty-word values are both $1$, and they first differ after a single operation.

---

Finite determination, effective full-solution reconstruction, and reconstruction of minimal linear realizations from finite public words are each governed by their respective inputs and validity conditions. In the next chapter, given total polynomial operations and Law residuals, we construct a uniform bound for deciding residual vanishing across all operation words using finitely many words.

[Previous Chapter: Reconstruction from Local Models](../ch22-reconstruction-from-local-models/) ·
[Overview](../) · [Common Notation](../notation/) ·
[Next Chapter: Uniform Finiteness of Polynomial Operations](../ch24-uniform-finiteness/)
