---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 20: Observation Sufficiency and Selection"
heading: "Chapter 20: Observation Sufficiency and Selection"
eyebrow: "Part VI · Chapter 20"
abstract: "Constructs isomorphism-invariant observations on families of realizations from state observations and Law readouts, distinguishing sufficiency for repair feasibility, common-candidate selection, and full solution-family recovery. Analyzes automorphism-fixed natural selection, topological local selection, global gluing from shared public values, and minimal public completion."
description: "Chapter 20 of the AAT / SHIGURE monograph: observation sufficiency, minimal queries, safe coarse-graining, selection obstructions, local visibility across admissible changes, faithful shared-value gluing, and minimal public completion."
order: 125
llmsLabel: "AAT Ch. 20: Observation Sufficiency and Selection"
sourcePath: "docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md"
---

To obtain answers about an unknown realization from maps that observe states, one must decide in advance in which states and what quantities are to be evaluated.
Being able to determine from the obtained answers whether a repair exists, being able to choose a single common repair, and being able to recover all repairs are sufficiency problems for three distinct outputs.
In this chapter, we construct observations on families of realizations and formulate the differences in sufficiency among these three outputs.
Furthermore, in selecting solutions, we clarify how automorphisms act on natural selection, how topology acts on local selection, and how gluing compatibility acts on global selection.
We also formulate the conditions for factoring local evaluations through public information across all admissible changes, the conditions for gluing solutions from matching shared values, and the minimal completion of missing public information.

## 20.1 From State Observations and Law Readouts to Observations on Families of Realizations

First, starting from state observations and Law evaluations on individual realizations, we construct isomorphism-invariant observations on an entire family of realizations.

**Construction 20.1 (Queries with designated evaluation states).**
Take a family $\mathcal U$ consisting of realizations and isomorphisms between them, and assign to each realization $A$ a state set $X_s(A)$ and a state observation $o_A:X_t(A)\to O$.
Here an isomorphism of realizations $\phi:A\to A'$ is required to satisfy the commutativity condition $o_{A'}\phi_t=o_A$ with the observation.
We further define the family $\mathcal X_s\to\mathcal U$ including states as the one whose objects are pairs $(A,x)$ (with $x\in X_s(A)$) and whose morphisms are isomorphisms $\phi:(A,x)\to(A',x')$ satisfying $\phi_s(x)=x'$.

A single query $j$ consists of a typed finite operation word $w_j:s\to t$ and a specification of an evaluation state $s_j(A)\in X_s(A)$ lying in its domain.
For the specification of the evaluation state, we require naturality $\phi_s(s_j(A))=s_j(A')$ for every isomorphism of realizations $\phi:A\to A'$, and set the observed value to

**Equation (20.1)**

```math
q_j(A)=o_A\bigl(w_{j,A}(s_j(A))\bigr)
```

For an operation word with multiple inputs, the state sort is replaced by the corresponding finite product.

For Law readouts as well, we use a similar section specifying the inputs to the Law.
This section is required to place the inputs in the evaluation domain of each term to be read out; when reading out both sides and the residual, we require the inputs to belong to $J_\ell^A$.
When reading out a designated quantity, we likewise require membership in the domain of that quantity.
We write $v_\ell(A)\in Y_\ell(A)$ for the evaluated value of both sides of the original formula, the residual, or the designated quantity, and $T_\phi:Y_\ell(A)\to Y_\ell(A')$ for the transport along an isomorphism $\phi:A\to A'$ in the sort of that value.
From the naturality of primitive evaluation, it follows that $T_\phi v_\ell(A)=v_\ell(A')$.

When turning this evaluated value into an observation into a fixed codomain $O_\ell$, we additionally specify a readout map $r_A:Y_\ell(A)\to O_\ell$, impose the commutativity condition $r_{A'}T_\phi=r_A$, and set $q_\ell(A)=r_A(v_\ell(A))$.
On the other hand, when retaining the value itself, we treat $v_\ell$ as a natural section over the value family $Y_\ell$, and do not compare values belonging to different carriers by equality in a fixed set.
For a residual in the sort of a fixed quantity, its coefficient value can be used directly as the readout.
Note that reading out only the residual of a mandatory Law yields the value $0$ in every model.
Which quantity, transport, and readout are used is explicitly specified as part of the query together with the original primitive formula and evaluation inputs.

When no natural section $s_j$ is available, we include in the input a set of allowed markings $M_j(A)\subseteq\mathop{\mathrm{dom}}\nolimits(w_{j,A})$ within the domain of the operation word $w_j$.
We require every isomorphism of realizations $\phi:A\to A'$ to transport $M_j(A)$ bijectively onto $M_j(A')$, and define the query on the marked family by $(A,x)\mapsto o_A(w_{j,A}(x))$.
Over the image of the map forgetting the marking—that is, over the subfamily of realizations satisfying $M_j(A)\ne\varnothing$—the condition that all allowed markings on the same realization $A$ yield the same value is equivalent to the unique determination of a common value $q_j(A)$ independent of the marking.

When taking the entire original family $\mathcal U$ as the input, we require the marking set $M_j(A)$ to be nonempty for every realization $A$.
For instance, if in some realization the state set, the codomain, and the marking set are all empty, a marked query may still exist, whereas no query from that realization into the empty codomain exists.
Moreover, for partial operations, the set of allowed markings can be empty even when the state set is nonempty.
Accordingly, whenever we forget markings and assemble observations below, we require for each query both nonemptiness of the markings and constancy of the value over all allowed markings.
When the codomain of evaluation varies with the coefficients, we replace the fixed set $O$ by a value functor $O(R)$.

Next, we verify how the observation assembled from the queries and readouts of Construction 20.1 behaves with respect to isomorphisms and coefficient changes.

**Proposition 20.2 (Naturality of generated observations).**
Take queries from Construction 20.1 and invariant Law readouts into fixed codomains.
For components that forget markings, assume that the set of markings in each realization is nonempty and that the value is constant over all of those markings.
Assembling these yields an isomorphism-invariant observation $q:\mathcal U\to B$, where $B$ is the product of the respective codomains, or its actual image, treated as a discrete groupoid.
Furthermore, if coefficient change commutes with all of the state sections or allowed markings, operation words, domains, state observations, Law evaluations, and value transports and readouts, then $q$ is also natural with respect to coefficient change.
Moreover, Law evaluations that retain the value itself form natural sections over the designated value family $Y_\ell$.

**Proof.**
First, we check invariance under an isomorphism of realizations $\phi:A\to A'$.
By [Theorem 2.6](../ch02-models-and-morphisms/), we obtain preservation of the domain of the operation word and the commutativity equation $\phi_t w_{j,A}(s_j(A))=w_{j,A'}(\phi_s s_j(A))$.
Substituting the naturality of the section $\phi_s(s_j(A))=s_j(A')$ and the commutativity of the state observation $o_{A'}\phi_t=o_A$ yields $q_j(A)=q_j(A')$.

Next, for Law evaluations, transporting the inputs of the Law along $\phi$ gives $T_\phi v_\ell(A)=v_\ell(A')$ by the preservation of evaluation under structure morphisms and ring homomorphisms in Theorem 1.8(2)–(3).
This gives a natural section over the value family $Y_\ell$.
In the case of a readout into a fixed codomain, using $r_{A'}T_\phi=r_A$ as well yields $r_{A'}v_\ell(A')=r_{A'}T_\phi v_\ell(A)=r_Av_\ell(A)$.
When reading out the truth value of a formula, applying the preservation of positive formulas to both the isomorphism $\phi$ and its inverse $\phi^{-1}$ yields agreement of truth values.
For a component that forgets markings, choosing one marking and transporting it along $\phi$ gives equal values, which by constancy within each fiber is independent of the choice of marking.

Assembling these components into the direct product yields a functor $q:\mathcal U\to B$.
For naturality with respect to coefficient change, it suffices to apply the assumed commutativity equations at each stage of evaluation in turn.
Since the comparisons for identity morphisms and two-step compositions agree with those of the original primitive data, the coherence conditions for naturality also hold. $\square$

Here we note the distinction between coordinate-independent readouts and readouts that retain a coordinate system as a marking.
The trace of a linear endomorphism $M$ of a finite free module is invariant under change of basis $M\mapsto gMg^{-1}$.
Indeed, for square matrices $P,Q$ over a commutative ring, $\mathop{\mathrm{tr}}\nolimits(PQ)=\sum_{i,j}P_{ij}Q_{ji}=\mathop{\mathrm{tr}}\nolimits(QP)$, so $\mathop{\mathrm{tr}}\nolimits(gMg^{-1})=\mathop{\mathrm{tr}}\nolimits(M)$.
By contrast, a specific single entry of a matrix generally changes under change of basis.
Hence a query that reads out a matrix entry is placed on a chart carrying the basis as a marking, and retains the transformation law under change of basis as well.
We thus draw a clear distinction between isomorphism-invariant readouts such as the trace and coordinate-designated readouts.

**Example 20.3 (Ledger states and unknown coefficients).**
Consider the ledger model of [Example 8.7](../ch08-constrained-changes-and-completions/), namely
$p(B,C)=B+C$,
$\mathop{\mathrm{apply}}\nolimits_u(B,C)=(B+\lambda u,C+(1-\lambda)u)$, and
$\mathop{\mathrm{compact}}\nolimits_t(B,C)=(B+\mu t,C-\mu t)$.
A query that takes a state $(B,C)$ as a marking and reads out the public value after executing `apply` with external input $u$ yields $B+C+u$, which does not depend on the unknown coefficients $\lambda,\mu$.
Similarly, the public value after `compact` is $B+C$, independent of the coefficients.
By contrast, fixing a basis and the zero state, the queries that evaluate `apply` and `compact` at input $1$ and read out the first coordinate return $\lambda$ and $\mu$, respectively.
Reading the public value and reading the unknown coefficients of the realization are different observations of the same operations.

## 20.2 Known Information, Observation Fibers, and Output Sufficiency

Next, we formulate the condition under which a target output is uniquely determined from already known information together with additional observations.
We further construct the family of all solutions as the source realization varies, and organize the levels of granularity of the outputs that an observation is expected to recover.

Let the known information be a map $\eta:\mathcal U\to S_{\mathrm{known}}$, fix its value $s$, and restrict the unknown inputs to the subfamily $\mathcal U_s=\{u:\eta(u)=s\}$.
In the set-level discussion below, we write $U_s$ for the set of objects (or of designated presentations) of this subfamily.
The set of values realizable by an observation $q$ is the image $q(U_s)$, and for each $b\in B$ we call the preimage $U_{s,b}=\{u:\eta(u)=s,\ q(u)=b\}$ the observation fiber.
An observation fiber is empty precisely when the given known information and observed value are incompatible with every input.
Therefore, when asking for the existence of a common solution from observed values, we consider only realizable observed values $b\in q(U_s)$.

**Theorem 20.4 (Factorization of outputs).**
For any sets $U_s,Z$, observation $q:U_s\to B$, and output map $f:U_s\to Z$, the following two conditions are equivalent:

1. There exists a unique map $\bar f:q(U_s)\to Z$ such that $f=\bar f q$.
2. For all $u,u'\in U_s$, if $q(u)=q(u')$ then $f(u)=f(u')$.

In particular, predicates asking for truth values can be treated in the same way by taking $Z=\{0,1\}$, and evaluations of quantities by taking $Z$ to be the designated codomain.
Moreover, for a group homomorphism $O:G\to Q$ and a subgroup $\Gamma\le G$, sufficiency of $O$ for deciding whether $g\in\Gamma$ is equivalent to the kernel inclusion condition $\ker O\subseteq\Gamma$.

**Proof.**
Condition 1 implies Condition 2 simply by substituting $u,u'$ into $f=\bar f q$.
Conversely, assuming Condition 2, for each $b\in q(U_s)$ we may choose some $u\in U_s$ with $q(u)=b$ and define $\bar f(b)=f(u)$.
By constancy on fibers this definition is independent of the choice of $u$, and since every point in the image $q(U_s)$ has a preimage, $\bar f$ is unique.

Consider the case of a group homomorphism.
If $O$ is sufficient for deciding $g\in\Gamma$, then every element having the same observed value as the identity element $1\in\Gamma$—that is, every element of $\ker O$—must belong to $\Gamma$.
Conversely, assume $\ker O\subseteq\Gamma$; if $O(g)=O(\gamma)$ for some $\gamma\in\Gamma$, then $\gamma^{-1}g\in\ker O\subseteq\Gamma$, whence $g\in\Gamma$.
Thus it suffices to test $O(g)\in O(\Gamma)$ on the image. $\square$

The factorization in Theorem 20.4 is a set-theoretic statement about functions.
For an output natural with respect to coefficient change, commutativity with all coefficient changes is additionally required; for a regular output, regularity of the corresponding map is additionally required.
Obtaining these properties from pointwise constancy on fibers requires additional constructions depending on the setting.

Next, rather than fixing a single input, we construct the family of all solutions obtained as the input realization $u\in\mathcal U$ itself varies.

**Construction 20.5 (Family of all solutions varying the source realization).**
Fix the admissibility rule $H$ and the fixed part $K_{\mathrm{fix}}$ of [Construction 8.8](../ch08-constrained-changes-and-completions/) over the coefficient base, and give a functor $a:\mathcal U\to\mathcal M$ specifying the input realizations.
First consider the setting in which, while varying input isomorphisms over the same coefficients, the record of admissible changes $\mathcal C_H$ is kept fixed.

Specify a set-valued evaluation target functor $E:\mathcal U\to\mathbf{Set}$ and a subfunctor $V\hookrightarrow E$.
Require the evaluation map $\widetilde v_u(c,\alpha)\in E(u)$ on all triples $(u,c,\alpha:\partial c\cong a(u))$ to be invariant under comparisons over a fixed input, and further to satisfy the transport condition

**Equation (20.2a)**

```math
\widetilde v_{u'}(c,a(\tau)\alpha)
 =E(\tau)\widetilde v_u(c,\alpha)
```

for every input isomorphism $\tau:u\to u'$.
For coefficient changes as well, specify the transport of all data and require it to commute with the evaluation map, the transport of input isomorphisms, and the comparisons for identities and composition.
Here Equation (20.2a) is a condition on the transport of primitive evaluation and is independent of comparison invariance over a fixed input.

From these data, define the objects of the family of all solutions $\mathcal F$ to be the quadruples

**Equation (20.2)**

```math
(u,c,\alpha,e),\qquad
\alpha:\partial c\xrightarrow{\sim}a(u),\quad
e\in V(u),\quad \widetilde v_u(c,\alpha)=e
```

where which endpoint $\partial=s,t$ is fixed is specified in advance.
A comparison morphism over an input isomorphism $\tau:u\to u'$ is a pair $(\tau,\gamma)$ with $\gamma:c\to c'$ satisfying $\alpha'\partial\gamma=a(\tau)\alpha$ and $e'=E(\tau)e$.
Identities and composition are defined componentwise.
By comparison invariance of evaluation and Equation (20.2a), these conditions are preserved under composition, and all components can also be transported under coefficient change.
This defines a projection functor $p:\mathcal F\to\mathcal U$.

The strict fiber consisting of morphisms lying over the identity morphism on an input $u$ is, directly from Equation (20.2), the constrained change family $\mathcal F^\partial_{a(u),H,V}$ of Chapter 8.
Moreover, defining transport along an input isomorphism $\tau:u\to u'$ by $(u,c,\alpha,e)\mapsto(u',c,a(\tau)\alpha,E(\tau)e)$, Equation (20.2a) and $E(\tau)V(u)=V(u')$ ensure that the image is again a solution, and the pair $(\tau,1_c)$ gives an isomorphism from the original solution.
Hence any object $(z,\beta:p(z)\cong u)$ of the 2-fiber lands in the strict fiber when transported along the isomorphism $\beta$.
The reverse direction is given by $z\mapsto(z,1_u)$, and the isomorphism above yields the round-trip natural isomorphisms.
Since morphisms correspond bijectively via the same commutativity equations, the 2-fiber and the strict fiber are equivalent categories.

When the admissibility rule also varies with the input $u$, one specifies a transport of records $T_\tau:\mathcal C_{H(u)}\to\mathcal C_{H(u')}$ and natural endpoint comparisons $\beta_{\tau,c}:\partial T_\tau c\cong\partial c$ from the transport of the underlying primitive rules, parameters, and witnesses, retaining also the comparisons for identities and composition together with their coherence conditions.
In this case, $(c,\alpha,e)$ is sent to $(T_\tau c,a(\tau)\alpha\beta_{\tau,c},E(\tau)e)$, and this transported record and identification are substituted into Equation (20.2a).
The second component of a morphism is taken to be $\gamma:T_\tau c\to c'$, with commutativity conditions $\alpha'\partial\gamma=a(\tau)\alpha\beta_{\tau,c}$ and $e'=E(\tau)e$.
By the same computation and the composition comparison of transport, one again obtains the family of all solutions $\mathcal F\to\mathcal U$ and the equivalence with the 2-fiber.

For the solution family $p:\mathcal F\to\mathcal U$ obtained in Construction 20.5, we clearly distinguish the following five levels of granularity of the output to be recovered from observations:

1. Nonemptiness of the fiber (existence or nonexistence of a solution).
2. A quantity attached to solutions.
3. A single concrete object (an individual solution).
4. An isomorphism class of objects.
5. The entire groupoid of the fiber.

The last output includes not only the objects but also all comparison morphisms and their composition structure.
The mere fact that two fibers belong to the same equivalence class of groupoids must not be taken to implicitly include a chosen categorical equivalence or its composition coherence.
Comparisons for recovering the family of all solutions as a functor are constructed in Chapter 22.

## 20.3 Common Candidates and Solution Selection

Between being able to decide from an observed value "whether a solution exists" and being able to return "a single commonly valid solution from the observed value alone," there is a difference in the order of quantifiers.
In this section, we formulate this distinction via a candidate validity relation.

Let $C_b$ be the parameter set of candidates used under the same observed value $b$.
Substituting a candidate $c\in C_b$ into a realization $u\in U_{s,b}$ and checking its admissibility against primitive operations, translations of operation words, fixed conditions, and Laws defines the validity relation $\mathrm{Valid}(u,c)$.
When a candidate $c$ does not yet include a completion, we retain all solutions of that completion and define $\mathrm{Valid}(u,c)$ as the nonemptiness of that solution set.
For the admissible rules of Chapter 8, evaluation of typed expressions supplies this substitution, and for polynomial rules, coefficient extraction and evaluation in Theorem 8.6 generate all candidates and all comparisons.

Here, the fact that a valid candidate maps to a valid candidate again under a coefficient change $R\to S$ is verified by induction on the finite syntax tree of expressions.
That is, sending the coefficients and parameters at the leaves along the ring homomorphism and using commutativity with the ring homomorphism at each step of addition, multiplication, and substitution sends residual $0$ to $0$.
Unit conditions are preserved by sending the specified inverses simultaneously, and both inverses of fixed identifications as well as commutativity equations of comparisons are preserved in the same way.
When a completion is required, sending all of its records in the same manner preserves the existence of a solution.
Note, however, that this is forward preservation of validity; backward reflection along an arbitrary ring homomorphism does not follow from this calculation.

For a single nonempty observation fiber $U_{s,b}$, we distinguish the following three quantifier orders:

**Equation (20.3)**

```math
\forall u\,\mathrm{Valid}(u,c),\qquad
\forall u\,\exists c\,\mathrm{Valid}(u,c),\qquad
\exists c\,\forall u\,\mathrm{Valid}(u,c)
```

The three formulas in Equation (20.3) express, in order: common validity of a designated candidate $c$, existence of a solution in each realization, and existence of a candidate common to the entire fiber.
A necessary and sufficient condition for the existence of a function that returns a valid candidate from the observed value alone is that for every realizable observed value $b\in q(U_s)$, the set of common candidates $\bigcap_{u\in U_{s,b}}\{c:\mathrm{Valid}(u,c)\}$ is nonempty.
Necessity follows by substituting the output of the function into each $u\in U_{s,b}$, and sufficiency follows by picking one element from this nonempty set of common candidates for each $b$.
Note that this last selection uses the axiom of choice in set theory.

**Example 20.6 (Solutions in each realization versus common candidates).**
Set $U=\{0,1\}$, let the observation $q$ be a constant map, let the candidate set be $C=\{0,1\}$, and define validity by $\mathrm{Valid}(u,c)\iff u=c$.
Then a solution exists for both realizations, so repair feasibility can be decided from the constant observation, yet the set of common candidates is empty.
If we add the query $u\mapsto u$, the two observation fibers become singletons, and a common candidate can be returned.

Candidate validity is also compatible with transport under isomorphisms of realizations.
If an isomorphism $\phi:u\to u'$ transports the candidate set via a bijection $C_b\to C_{b'}$ and preserves primitive evaluation, then $\mathrm{Valid}(u,c)\iff\mathrm{Valid}(u',\phi c)$.
Consequently, under a comparison that transports the entire fiber of realizations bijectively, the set of common candidates is also transported bijectively.
On the other hand, when requiring uniform validity for a candidate $c$ natural over all algebras, one imposes $\mathrm{Valid}(u,c_S)$ for every $R$-algebra $S$ and every $u\in U_{b_S}(S)$.
This universal condition remains valid under further coefficient changes, whereas asking for validity only at points over a fixed field quantifies over a different range of realizations.

## 20.4 Minimal Observations and Finite Queries

Once observation sufficiency is obtained, the next question is one of information quantity: what is the minimum number of queries needed to complete the decision?
In this section, in the most fundamental setting of observing a group action, we simultaneously give a characterization of sufficient query sets, the optimal number of queries including adaptive procedures, and computability from finite tables.

**Theorem 20.7 (Observing an action and optimal query count).**
Suppose a group $G$ acts on a set $X$ from the left, and let $\Gamma\le G$ be the subgroup of compliant elements.
Take an arbitrary element $g\in G$ as the unknown input, and take the allowed queries to be obtaining the exact image $gx$ at any point $x\in X$.
For a subset $J\subseteq X$, set the pointwise stabilizer to $G_{(J)}=\{g\in G:\forall x\in J,\ gx=x\}$.
Then the following three statements hold:

1. Observation on $J$ is sufficient for deciding $g\in\Gamma$ if and only if $G_{(J)}\subseteq\Gamma$.
2. Among all deterministic procedures that terminate after finitely many queries and answer correctly on every input, the minimum worst-case query count is
   $\min\{|J|:J\subseteq X\text{ is finite},\ G_{(J)}\subseteq\Gamma\}$.
   When no finite sufficient set exists, we define this minimum to be $\infty$, and in that case no deterministic procedure exists that terminates and answers correctly on every input.
3. If $G,X$, the action, and the subgroup $\Gamma$ are given as finite tables, then the existence of a finite sufficient set can be decided by a finite computation.
   When one exists, a minimum sufficient set and a correct decision procedure can be generated; when none exists, witness data proving nonexistence can be generated.

**Proof.**
First we prove item 1.
For two inputs $g,h\in G$, having identical observed values on all of $J$ is equivalent to $gx=hx$, i.e. $h^{-1}gx=x$, for all $x\in J$, which is equivalent to $h^{-1}g\in G_{(J)}$.
Hence, if observation on $J$ is sufficient, the observation fiber $G_{(J)}$ of the identity element $1\in\Gamma$ must be contained in $\Gamma$.
Conversely, if $G_{(J)}\subseteq\Gamma$, then because the subgroup $\Gamma$ is closed under multiplication, two inputs with the same observed values agree in their membership in $\Gamma$, and sufficiency follows from Theorem 20.4.

Next we prove the lower bound in item 2.
A deterministic procedure is a rule that, given the finite sequence of previous queries and answers, returns either the next point to query or a final decision, making the same next move for the same sequence of answers.
Internal computational cost is not counted, and repeating a query at the same point is counted once for each occurrence.
Take any procedure that terminates and answers correctly on every input, and consider its execution on the identity element $1\in G$.
Since this execution terminates in finitely many steps, let $J$ be the set of points queried during it.
Every $g\in G_{(J)}$ returns the exact same answer as the identity element $1$ at every step of this execution, so by induction using determinism it reproduces the same sequence of queries and the same final decision.
Since the final decision for the identity element is "compliant," correctness of the procedure implies $g\in\Gamma$.
Thus $G_{(J)}\subseteq\Gamma$, and by item 1, $J$ is a finite sufficient set.
Moreover, $|J|$ is at most the length of the execution on the identity element, so the worst-case query count of every correct procedure is at least the minimum cardinality of a finite sufficient set.
When no finite sufficient set exists, finite termination on the identity element itself leads to a contradiction.

Next we prove the upper bound in item 2.
If a finite sufficient set $J$ exists, consider the procedure that queries all points of $J$ in a fixed predetermined order and returns whether the resulting observation fiber contains an element of $\Gamma$.
By item 1, this procedure is correct on every input, and its query count is exactly $|J|$.
Since a nonempty set of nonnegative integers has a minimum, combining this with the lower bound yields the equality for the optimal value.

Finally we prove item 3.
When the data are given by finite tables, enumerate all subsets $J\subseteq X$ in order of nondecreasing cardinality, and for each $J$ test whether "$g|_J=1\Rightarrow g\in\Gamma$" holds for all $g\in G$.
The first set $J$ found is a minimum sufficient set, and checking membership in $\Gamma$ across all $g\in G$ matching the answer sequence from the table executes the correct decision procedure above.
On the other hand, if all candidates fail—in particular, if $J=X$ fails—scanning the table yields an element $g\in G_{(X)}\setminus\Gamma$.
The identity element $1$ and this $g$ return the same answer on every allowed query while having different decision outcomes, so they provide witness data proving the nonexistence of a correct procedure.
(For example, this situation actually occurs when the two-element group acts trivially on a one-point set and $\Gamma$ is the trivial subgroup.)
Since all enumerations are finite, this computation always terminates. $\square$

For query sets, $J\subseteq J'$ implies $G_{(J')}\subseteq G_{(J)}$, so adding observations preserves sufficiency.
This inclusion order differs in both direction and subject from the coarse-graining order ("identifying more") treated in the next section.

## 20.5 Safe Resolutions and the Three Selection Problems

When coarsening observations to identify multiple objects or values, one often wishes to choose the coarsest resolution within the range where diagnostic cohomology is preserved.
However, even when maximal safe resolutions exist, a natural choice compatible with symmetry does not necessarily exist.
In this section, we construct safe coarse-grainings from finite primitive tables, show that the existence of a natural selection is determined by the existence of an automorphism-fixed element, and formulate the three selection problems for general solution families.

**Construction 20.8 (Generation of safe coarse-grainings from finite primitive tables).**
Give nonempty finite sets $S_0,T_0,V_0$, a surjective reading $r:S_0\to T_0$, a table of loopless directed simple edges on $V_0$, and a nonempty support $T_v\subseteq T_0$ for each vertex $v\in V_0$.
Define the support of a fine edge $e:v\to w$ to be $T_v\cap T_w$, assume there are no 2-dimensional faces, and take the diagnostic coefficients to be the rational field $\mathbb Q$.

Let the candidates for coarse-graining be all pairs of equivalence relations $R=(R_T,R_V)$ on $T_0$ and $V_0$.
Write $R\le R'$ for inclusion of equivalence relations, so that the right-hand side represents a coarser identification.
Write $r_T:T_0\to T_0/R_T$ for the quotient map by $R_T$ (this is a different map from the original reading $r:S_0\to T_0$).

For a given pair $R=(R_T,R_V)$, define the quotient graph and quotient supports as follows:

- Set the support of a quotient vertex $[v]$ to $\bigcup_{w\in[v]}\{[t]:t\in T_w\}$.
- If both endpoints of an original edge fall into the same quotient vertex, contract that edge; if they fall into distinct quotient vertices, take the ordered pair as a quotient edge. Merge parallel images in the same direction into a single quotient edge, while keeping images in opposite directions distinct as separate quotient edges.
- Recompute the support of each quotient edge as the intersection of the supports of its two quotient endpoints.

This uniquely determines all quotient readings and all quotient graphs from the primitive table.

Next, for any subset $A\subseteq T_0/R_T$, let $K^R_A$ be the subgraph consisting of quotient cells whose support meets $A$, and on the fine side take the subgraph $K_{r_T^{-1}A}$ whose support meets $r_T^{-1}A$.
Define a chain map sending each vertex to the corresponding quotient vertex, each uncontracted edge to the corresponding quotient edge, and each contracted edge to $0$.
Since the endpoint difference of a contracted edge is $0$ on the quotient side and support witnesses can be sent to the quotient, this map commutes with the differential.
Taking duals yields the comparison morphism of cochain complexes

**Equation (20.4)**

```math
F_{R,A}:C^\bullet(K^R_A;\mathbb Q)
 \longrightarrow C^\bullet(K_{r_T^{-1}A};\mathbb Q)
```

This is precisely the construction of [Proposition 16.2](../ch16-diagnostic-families/) in the case without faces.
We define a candidate $R$ to be safe if the induced map $H^1(F_{R,A})$ is an isomorphism for every subset $A\subseteq T_0/R_T$.

There are only finitely many partition pairs $R$ and subsets $A$.
Computing a basis of $H^1=C^1/\mathop{\mathrm{im}}\nolimits d^0$ and the comparison matrix from the endpoint-difference matrix by Gaussian elimination over $\mathbb Q$, and testing whether its kernel and cokernel are zero, generates both the set of safe candidates and all maximal safe elements with respect to the inclusion order in a finite computation.
Since Equation (20.4) is the identity map for the identity partition, the set of safe candidates is nonempty, and by finiteness maximal safe elements always exist.

As isomorphisms of the primitive input, we take all triples of bijections between $S_0,T_0,V_0$ that commute with the reading $r$ and preserve both the existence of edges and membership in supports in both directions.
The triple of inverse bijections satisfies the same preservation equations.
Enumerating the respective finite permutations and comparing primitive tables also generates all automorphisms in a finite computation.
A partition pair $R$ is naturally transported by these bijections.
Under this transport, quotient supports and quotient edges map to the same defining formulas, and the complexes and comparison matrices on both sides of Equation (20.4) correspond by permutations of bases.
Hence automorphisms of the primitive input preserve the set of safe candidates and its inclusion order (invariance of safety is not imposed externally as a separate assumption).

Under Construction 20.8, the condition for being able to select one maximal safe element naturally with respect to isomorphisms is completely characterized as follows.

**Theorem 20.9 (Natural maximal safe elements and fixed elements).**
On the groupoid of all inputs isomorphic to an input $M$ of Construction 20.8, the existence of a selection of one maximal safe element for each object that is natural with respect to all isomorphisms is equivalent to the existence of a maximal safe element of $M$ fixed by every element of the automorphism group $\mathop{\mathrm{Aut}}\nolimits(M)$.
Furthermore, the existence of such an element and its selection on the original input $M$ can be decided and generated by a finite computation from the finite table of Construction 20.8.

**Proof.**
If a natural selection exists, applying its naturality to each automorphism of $M$ immediately shows that the maximal safe element chosen for $M$ is fixed by every automorphism.

Conversely, suppose there exists a maximal safe element $R$ fixed by every automorphism.
For any input $M'$ isomorphic to $M$, choose an isomorphism $a:M\to M'$ and return the transport $aR$.
If another isomorphism $b:M\to M'$ is chosen, then the composite $b^{-1}a\in\mathop{\mathrm{Aut}}\nolimits(M)$ fixes $R$, so $aR=bR$; thus this assignment is independent of the choice of $a$.
Moreover, for any isomorphism $c:M'\to M''$, we have $c(aR)=(ca)R$, so the selection is natural with respect to all isomorphisms.
Since transport along an isomorphism is an order isomorphism for inclusion, maximality is also preserved.

In a finite computation, one enumerates all maximal safe elements and all automorphisms via Construction 20.8 and tests whether there is a maximal safe element fixed by every automorphism.
If a fixed element is found, the transport construction above yields a natural selection. $\square$

**Example 20.10 (Maximal elements exist, yet cannot be chosen naturally).**
Take $S_0=T_0=\{*\}$, three vertices $0,1,2$ with directed edges $0\to1\to2\to0$, and support $\{*\}$ for every vertex.
Under the identity partition, the graph is a cycle of length $3$, so $H^1$ is $1$-dimensional.
Merging any two vertices yields a graph with two vertices and two oppositely directed edges, whose $H^1$ is also $1$-dimensional.
The comparison map preserves the sum around the cycle and is therefore an isomorphism, so this merge is safe.
On the other hand, merging all three vertices contracts every edge and gives $H^1=0$, which is not safe.
Thus the maximal safe elements are the three two-vertex merges, and the rotational automorphism permutes these three cyclically.
Hence no maximal safe element is fixed by every automorphism.

By contrast, for an input consisting of two vertices and a single edge, $H^1=0$ both before and after merging all vertices, so the total merge is the unique—and hence automorphism-fixed—maximal safe element.
In this way, the existence of maximal safe elements and the existence of a natural selection clearly separate.

These observations lead to the selection problems for general solution families.
When a discrete family of candidates is treated as a set-valued functor on a groupoid, the existence of a natural selection on each isomorphism class corresponds, by the same argument as in Theorem 20.9, to the existence of a candidate fixed by automorphisms.
On the other hand, for a groupoid-valued family of solutions, one additionally needs isomorphisms between a candidate and its transports by automorphisms, together with coherence conditions for composition.
This is a stronger requirement than merely choosing a fixed isomorphism class.

Furthermore, in geometric families, the feasibility of local selection depends on the chosen topology.

**Example 20.11 (Solutions in geometric fibers versus regular sections).**
Over an algebraically closed field $k$ of characteristic different from $2$, define the morphism of multiplicative group schemes $p:\mathbb G_m\to\mathbb G_m$ by $p(z)=z^2=t$.
Every geometric fiber has two solutions.
This morphism itself is a surjective étale cover, and on its pullback along itself $z$ gives a section.
Here étaleness follows from the invertibility of the derivative $2z$, and surjectivity follows from the existence of square roots at each geometric point.

On the other hand, if a global regular section existed, there would have to be a unit $a(t)\in k[t,t^{-1}]^\times$ satisfying $a(t)^2=t$.
However, because the difference between the highest and lowest degrees is additive under multiplication, units of the Laurent polynomial ring are limited to the form $ct^m$ ($c\in k^\times,\ m\in\mathbb Z$), and no integer $m$ satisfies $2m=1$.
Even for a Zariski-local section, if one existed it would yield a square root of $t$ in the function field $k(t)$, which does not exist because the valuation (order) at $t=0$ is odd.
Thus the feasibility of local selection depends on the specified topology.

In light of these contrasts, we organize the selection problems for a general family of solutions as follows.

**Problem 20.12 (Selection in a family of solutions).**
For the same projection $p:\mathcal F\to\mathcal U$ defined in Construction 20.5, characterize the following three properties directly from the primitive admissibility rules, fixed conditions, and evaluations:

1. Conditions strengthening the existence of a solution in each realization to the existence of a common candidate in each observation fiber.
2. Conditions for the existence of an automorphism-fixed point for discrete candidates, and conditions for the existence of a natural section equipped with coherent isomorphisms for groupoid-valued candidates.
3. Conditions for the existence of local sections in a specified topology, and conditions for the existence of a global regular section.

There are concrete connections between these selection problems and the theories in the preceding and following chapters.
First, using the realization scheme of [Theorem 10.8](../ch10-descent-of-realizations-and-changes/) and admissibility and evaluation conditions satisfying the locality of Definition 10.7, when local solutions and isomorphisms on overlaps satisfy the cocycle condition on triple intersections, they glue to a global object of the family of all solutions.
Conversely, restricting a global object to each piece of the cover recovers that cocycle, so this correspondence is an equivalence of categories including all comparison morphisms.

Second, for the homomorphism $r:G\to Q$ and compliant subgroups $\Gamma,\Delta$ of [Chapter 15](../ch15-generated-comparisons/), the fiber of compliant lifts of a designated $\delta\in\Delta$, whenever nonempty, is a right torsor under the kernel $L=\ker(r|_\Gamma)$.
Taking the difference relative to one chosen lift gives this action, whereas choosing lifts compatible with composition for all visible changes requires the section to be a group homomorphism.
This is a concrete instance of the composition coherence condition in natural selection.
Moreover, the categorical equivalence of families of all solutions constructed in Chapter 22 sends sections and their overlap isomorphisms to one another, and via the round-trip natural isomorphisms makes these selection problems themselves correspond.

Finally, we state the connection between the diagnostic complexes of Chapter 16 and the linear repair problem of the next chapter.
For a finite-dimensional complex $D$ of Chapter 16 and a designated class $x\in H^n(D)$, specifying dual cycle classes $[z_j]$ makes the periods $q_j(x)=\langle x,[z_j]\rangle$ linear readouts of Construction 20.1.
By Theorem 16.15, if these classes span the entire dual space, then vanishing of all periods $(q_j(x))_j=0$ is equivalent to $x=0$.
Under a comparison morphism of complexes $f:D\to D'$, we have $\langle H^n(f)x,[z']\rangle=\langle x,H_n(f^\vee)[z']\rangle$, so pulling back dual cycles directly compares the same queries.
Hence, if the comparison with the actual obstruction preserves and reflects the vanishing of the designated class, these period observations are sufficient for deciding repair feasibility.
In the next chapter, we apply this same dual evaluation to the quotient space by the correction image and strictly compare the information needed to decide feasibility with the information needed to select a concrete numerical repair.

## 20.6 Safety for All Law Families and Finite-Width Observations

We now explain, from the Law-valued complexes of [Definition 16.1](../ch16-diagnostic-families/), why safety in Construction 20.8 was defined via the degree-$1$ comparisons over all subsets. Here we fix a finite Source, two readings $q_c=\rho q_f$, supported cell systems, and the primitive comparison of Proposition 16.2. Over a field $\Lambda$, we write the comparison associated with a support subset $A\subseteq T_c$ as

```math
u_A:C_\bullet(K_c[A];\Lambda)^\vee
 \longrightarrow C_\bullet(K_f[\rho^{-1}A];\Lambda)^\vee
```

We call this comparison **safe** if $H^1(u_A)$ is an isomorphism for every $A$.

**Theorem 20.13 (All sufficient Law families and support safety).**
The following two conditions are equivalent:

1. The comparison is safe.
2. For every finite Law evaluation family sufficient for $q_c$, the degree-$1$ comparison of the generated Law-valued diagnostics is an isomorphism.

In condition 2, "every family" allows evaluations obtained by pulling back arbitrary finite-valued maps on $T_c$ along $q_c$. In particular, it allows the membership indicator function of any subset $A\subseteq T_c$. This indicator function is obtained by declaring the finite table $T_c\to\{0,1\}$ as a primitive observation. The quantification here differs from testing only a small number of already fixed Law evaluations.

**Proof.** Any sufficient evaluation $\lambda_\ell$ descends to $T_c$. Taking the value set $A_a\subseteq T_c$ of each occurrence label $a=(\ell,w)$, the very coordinates of Definition 16.1 give

```math
D_{q_c}^\bullet=\bigoplus_a C_\bullet(K_c[A_a];\Lambda)^\vee,
\qquad
F=\bigoplus_a u_{A_a}
```

Since both the differential and the comparison preserve labels, finite direct sums commute with cohomology as well as with kernel and cokernel computations. Hence condition 1 implies condition 2.

Conversely, for any nonempty $A$, take the evaluation $\lambda_A(s)=\mathbf1_A(q_c(s))$. The component for value $1$ is precisely $u_A$. If the comparison of the direct sum is an isomorphism, then by the inclusions and projections of the direct summands, $H^1(u_A)$ is also an isomorphism. For $A=\varnothing$, both complexes are zero. This exhausts all support subsets. $\square$

Construction 20.8 is the specialization of this theorem to cell systems without faces. Even for finite cell systems with faces, one can test the same safety by computing $\ker d^1/\mathop{\mathrm{im}}\nolimits d^0$ and the comparison matrix. The elementary deformations of [Theorem 16.22](../ch16-diagnostic-families/) yield chain homotopy equivalences on every support component and are therefore safe for every sufficient Law family. [Theorem 16.25](../ch16-diagnostic-families/) supplies the additional conditions carried by $q$ and $Z$ on the intersection when passing safety of two regions to the global level.

Next, we examine what can be decided when the size of the supports inspected is bounded in advance. Define the width-$k$ observation to be the family of degree-$1$ comparisons $H^1(u_A)$ for all $|A|\le k$, retaining the spaces on both sides of each comparison, the morphisms, and the restrictions along support inclusions up to commuting isomorphisms. Define a finite Law family to have width at most $k$ if the value set $A_a$ of every occurrence label satisfies $|A_a|\le k$.

**Theorem 20.14 (Separation for arbitrary finite width).**
For each $k\ge0$, there exist two primitive comparisons with the same Source, readings, and vertex supports whose width-$k$ degree-$1$ comparison observations coincide completely, while only one of them is safe. Moreover, their degree-$1$ diagnostic comparisons coincide for every sufficient Law family of width at most $k$.

**Construction and Proof.** Set $n=\max(2,k+1)$, $C=\mathbb Z/n\mathbb Z$, $S=C\times\{0,1\}$, and take $q_c(i,b)=i$ and $q_f=\mathrm{id}_S$. Let the coarse cell system consist of a single vertex with support $C$, and no edges or faces. Let the fine vertices have distinct names $v_i,w_i$ with supports

```math
T_{v_i}=\{i\}\times\{0,1\},\qquad
T_{w_i}=\{i,i+1\}\times\{0,1\}
```

Let the fine edges on the cycle side be $a_i:v_i\to w_i$ and $b_i:w_i\to v_{i+1}$, and on the path side those obtained by removing only $a_0$. Neither side has faces. From the intersection of endpoint supports, the edge supports are

```math
T_{a_i}=\{i\}\times\{0,1\},\qquad
T_{b_i}=\{i+1\}\times\{0,1\}
```

These equalities hold even when $n=2$. Let the comparison send every fine vertex to the coarse vertex and every fine edge to the degenerate symbol. Since endpoint images match and support inclusions hold, Proposition 16.2 generates actual cochain comparisons.

The fine cells selected by $A\subseteq C$ are completely given by the following table:

| Cell | Selection condition |
| --- | --- |
| $v_i$ | $i\in A$ |
| $w_i$ | $i\in A$ or $i+1\in A$ |
| $a_i$ | $i\in A$. On the path side, $a_0$ itself is absent |
| $b_i$ | $i+1\in A$ |

The path side is always a subgraph of a path. Even on the cycle side, whenever $A\ne C$, the vertex $v_j$ for a missing $j\notin A$ and its two incident edges are removed, so the selected graph is a forest. Any $1$-cochain on a forest is the differential of a vertex function obtained by summing oriented edge values from the root of each connected component. Therefore the fine $H^1$ vanishes on both sides. The coarse $H^1$ vanishes for every $A$, so every comparison with $|A|\le k<n$ is $0\to0$. Since the support-inclusion maps are also the unique maps between zero spaces, the entire observation families coincide.

On the other hand, on the full support of the cycle side, the period

```math
\mathop{\mathrm{per}}\nolimits (z)=\sum_{i\in C}\bigl(z(a_i)+z(b_i)\bigr)
```

vanishes on the image of $d^0$. If the period is zero, then the cumulative sum around the cycle returns to the starting value, so a vertex primitive exists. The $1$-cochain taking value $1$ on $a_0$ and $0$ on all other edges has period $1$. Hence on the full support, the fine $H^1$ is $\Lambda$ and the comparison is $0\to\Lambda$, losing safety. The path side has $H^1=0$ even on the full support and is therefore safe.

Applying the same calculation to each value set $A_a$ of a sufficient Law family shows that every block of a width-$k$ family is a zero comparison. A single constant Law witnessing the difference in safety has value set equal to all of $C$, and its diagnostic defect is $(0,0)$ on the path side and $(0,1)$ on the cycle side. For $k=0$, the same construction works with $n=2$, where the only observed support is the empty set; in this case, a finite Law family of width $0$ is one with no occurrence labels. $\square$

Therefore, when full-support safety is the target output, any fixed finite-width degree-$1$ comparison observation fails the fiber constancy condition of Theorem 20.4. Here the agreeing observation is the specified family of $H^1$ comparisons. For example, when $n=2$ and $A=\{0\}$, the selected graph on the cycle side is a three-vertex path with $H^0\cong\Lambda$, whereas on the path side $a_0$ is absent, yielding two connected components and $H^0\cong\Lambda^2$.

**Example 20.15 (Reading a class invisible at finite width via degree $0$ on the intersection).**
Split the cycle side of Theorem 20.14 into $A=\{0\}$ and $B=C\setminus\{0\}$. Both regions on the fine side are connected paths, and their actual cell intersection consists of the two vertices $w_{-1},w_0$. On the coarse side, both regions and their intersection are a single point. Note that here the actual cell intersection is nonempty even though $A\cap B=\varnothing$. The difference restrictions are

```math
r_c^0:\Lambda^2\to\Lambda,\quad(x,y)\mapsto x-y,
\qquad
r_f^0:\Lambda^2\to\Lambda^2,\quad(x,y)\mapsto(x-y,x-y).
```

Hence $Q_c=0$, $Q_f=\Lambda^2/\Delta\Lambda\cong\Lambda$, and $q:0\to\Lambda$, while all local and intersection $H^1$ spaces vanish, so $Z=0$. The cokernel in Theorem 16.25 coincides with this $\mathop{\mathrm{coker}}\nolimits q$.

Writing the intersection in the order $(w_{-1},w_0)$, set $z=(0,1)$. Taking the vertex function $x(w_{-1})=x(v_0)=0,\ x(w_0)=1$ on $A$ and zero on $B$ makes its difference restriction equal to $z$. Gluing the differentials yields the $1$-cochain taking value $1$ only on $a_0$, whose period is $1$. This shows concretely on the same primitive input how the connecting morphism from degree $0$ on the intersection generates the nonzero global diagnostic class on the full support.

## 20.7 Endpoint Observation Kernels and Deciding Compliance

**Corollary 20.16 (Condition for deciding compliance of an isomorphism comparison from observations).**
Take the observation functor $O$ and the isomorphism comparison $c:X\to Y$ of [Theorem 15.12](../ch15-generated-comparisons/).
Let the unknown input be a pair of endpoint changes $(a,b)\in G_X\times G_Y$, the observation be $r(a,b)=(O(a),O(b))$, and the predicate to be decided be $bc=ca$.
This decision is determined from the observation alone if and only if the target endpoint observation homomorphism $r_Y$ is injective.
When this condition holds, the decision is given by checking

```math
O(b)\,O(c)=O(c)\,O(a)
```

on the actual observed values.

**Proof.**
By Theorem 20.4, sufficiency is equivalent to $K=\ker r\subseteq\Gamma$, which is equivalent to the information-loss set $K/(K\cap\Gamma)$ being a single point.
By Theorem 15.12, the latter is equivalent to $K_Y=1$, i.e. injectivity of $r_Y$.
In that case, the displayed equation on observations means $r_Y(b)=r_Y(cac^{-1})$, which by injectivity returns to $bc=ca$.
Conversely, if there exists $1\ne k\in K_Y$, then $(1,1)$ and $(1,k)$ have the same observed values while only the former preserves the comparison. $\square$

The subject of this corollary is the commutativity of a pair of endpoint isomorphisms with a designated comparison.
For an isomorphism comparison we have $T:K_X\xrightarrow{\sim}K_Y$, so if the decision is sufficient then $K_X=K_Y=1$, and $r$ itself is injective.
Consequently, the endpoint changes are also uniquely recovered from any realizable observed pair.

## 20.8 Public Observations of Realizations by Finite Words

This section uses Setting 23.7 and Theorems 23.9–23.10 from Section 23.4 in advance. Because the constructions and proofs in that section do not depend on Chapter 6 or Chapter 20, one may read the finite reconstruction in Section 23.4 first and then return to this public observation as a consequence.

**Corollary 20.17 (Finite queries determining minimal linear realizations).**
In the family of minimal realizations of [Setting 23.7](../ch23-finite-determination/), the finite family of queries

```math
q_{w,a,b}(A)=\bigl(o_tT_wi_u(a)\bigr)_b
```

indexed by all typed words $w:u\to t$ of length at most $2N-1$, standard input basis vectors $a$, and output coordinates $b$ determines the realization up to unique isomorphism. The evaluation state is the primitive input $i_u(a)$, and since isomorphisms preserve inputs, it satisfies the naturality condition of Construction 20.1. The image of this public observation equals the family of finite tables satisfying the minor, shift, and Law conditions of Theorem 23.10. This correspondence also commutes with arbitrary coefficient changes.

**Proof.**
Since the numbers of operation names, sorts, input basis vectors, and output coordinates as well as the word length are finite, the family of queries is finite. An isomorphism preserving inputs, operations, and observations preserves each value; conversely, if all values agree, Theorem 23.9 constructs a unique isomorphism. The two-way constructions of Theorem 23.10 supply the image conditions and the reconstruction of the realization, and its locally split presentation gives compatibility with arbitrary base change. $\square$

This gives a uniform upper bound on the length of public words and is distinct from the problem of minimizing the cardinality of a subset of candidate queries. Since the two realizations in Example 23.11 agree on all public queries of length at most $2N-2$, the word-length upper bound itself cannot be lowered. On the other hand, when reconstructing the actual state module from the values of the finite table, one uses open charts defined by minors and does not require the choice of a single global basis as input.

**Remark (Connection to root observations and selection).**
Consider selecting a single root as output from the observation of the root set given by the spectral diagnostics of Chapter 16. In the finite étale family of roots of [Proposition D.9](../appendix-d-finite-roots-and-stalks/), this selection corresponds to a fixed point of the monodromy. Example D.10, namely $z^2-t$, is a case where the root-set diagnostic descends yet a single root cannot be chosen globally, realizing the distinction made in this chapter between observation sufficiency and output selection.

## 20.9 Local Visibility Across All Admissible Changes

Whether a Law can be evaluated from public information depends not only on the public map, but also on the entire space of candidate changes being compared. Being able to evaluate it once at a baseline state does not guarantee that it can still be evaluated from the same information after a change.

**Setting 20.18 (Candidate changes and public readouts).**
Let $\Omega_H$ be the set of objects obtained by applying the admissibility rules of Chapter 8 to a baseline object. Multiple change records yielding the same object are treated as the same point in this set. On each patch $i$, we are given a local evaluation $e_i:\Omega_H\to Z_i$ at designated inputs and a public readout $r_i:\Omega_H\to O_i$. For partial evaluations, definedness is included in the value so that undefined and defined values are distinguished.

An evaluation $e_i$ is called **locally visible** if there exists a map $\bar e_i$ on the actual public image $r_i(\Omega_H)$ satisfying $e_i=\bar e_i r_i$. By Theorem 20.4, if such a map exists, it is unique.

For an affine family of changes, using a commutative ring $R$ and finite matrices, we specify

**Equation (20.5)**

```math
\Omega_H=x_0+\mathop{\mathrm{im}}A\subseteq R^n,\qquad
r_i(x)=R_i x,\qquad e_i(x)=L_i x-c_i
```

We do not require injectivity of $A:R^m\to R^n$. Even when satisfaction of a Law is judged by the vanishing of the residual $e_i=0$, here we treat sufficiency for recovering the entire residual value.

**Theorem 20.19 (Kernel condition for visibility on a change orbit).**
Local visibility of the evaluation in Equation (20.5) is equivalent to

**Equation (20.6)**

```math
\ker(R_iA)\subseteq\ker(L_iA)
```

When this holds, a unique $R$-linear map $\phi_i:\mathop{\mathrm{im}}(R_iA)\to Z_i$ is defined by $\phi_i(R_iAt)=L_iAt$, and

```math
\bar e_i(R_ix_0+y)=L_ix_0-c_i+\phi_i(y)
```

gives an affine factorization on the actual public image, where $Z_i$ is the free codomain module of $L_i$.

**Proof.**
Assume visibility and take $t\in\ker(R_iA)$. Since $x_0$ and $x_0+At$ have the same public value, the difference of their evaluations $L_iAt$ is zero. Hence Equation (20.6) holds.

Conversely, assume Equation (20.6). If $R_iAt=R_iAt'$, then $t-t'\in\ker(R_iA)$, so $L_iAt=L_iAt'$. Thus the displayed map $\phi_i$ is well-defined independently of the representative and preserves addition and scalar multiplication. Since the public image is $R_ix_0+\mathop{\mathrm{im}}(R_iA)$, the formula above assigns an evaluation to every public value. Because every public value has a preimage, it is unique. $\square$

This proof works even when the parameter $t$ represents the same state redundantly: indeed, if $At=0$, then $R_iAt=L_iAt=0$. Over a field, Equation (20.6) is equivalent to the row space of $L_iA$ being contained in the row space of $R_iA$, which can be decided by finite Gaussian elimination.

**Example 20.20 (Fixed point, admissible directions, and extension over the integers).**
On $k^2$, set $r(x,y)=x$ and $e(x,y)=y$. At the baseline point $(0,0)$ alone, the evaluation is zero; however, if the change family is all of $k^2$, then $(0,0)$ and $(0,1)$ cannot be distinguished from public information. If the change family is restricted to the diagonal $\{(t,t):t\in k\}$, then $e=r$. Thus the mere appearance of $y$ in the formula does not determine visibility; the admissible directions are also required.

Next, take $R=\mathbb Z$, $\Omega_H=\mathbb Z$, $r(t)=2t$, and $e(t)=t$. Since both kernels are zero, $\bar e(2t)=t$ is defined on the actual image $2\mathbb Z$. On the other hand, a linear extension to all of $\mathbb Z$ would require $2\bar e(1)=1$ and therefore does not exist. Factorization on the actual image and linear extension to the entire ambient free module are distinct conditions.

## 20.10 Publicly Shared Values and Gluing of Solutions

In addition to being able to evaluate each Law from public values, one must be able to verify that separately chosen local candidates form parts of the same global object. In this section, we treat the case where the fibers of local candidates are retained while their shared values are compressed for matching.

**Construction 20.21 (Local candidates and shared matching from primitive conditions).**
Take a finite set of coordinates $V$ and a finite cover $(V_i)_{i\in I}$ of $V$. Let $D_v$ be the value domain of each coordinate $v$. Give the admissible change conditions relative to a baseline object as predicates $H_\alpha$ on finite supports $W_\alpha\subseteq V$, and assign each condition to a patch containing its support. Fixed values, admissible forms of operations, and reference conditions are all included in this family of conditions.

Let the candidate set $X_i\subseteq\prod_{v\in V_i}D_v$ of patch $i$ be the family of tuples satisfying all primitive conditions assigned to patch $i$. Let the global candidates $\Omega_H$ be the family of tuples on $V$ satisfying all conditions in the same family. Also assign each target Law to a patch containing its support. Write $e_i:X_i\to Z_i$ for the combined evaluation map of those Laws and $Z_i^{\mathrm{ok}}\subseteq Z_i$ for the admissible evaluation values, and set

```math
F_i=e_i^{-1}(Z_i^{\mathrm{ok}}),\qquad
F=\{x\in\Omega_H:\ x|_{V_i}\in F_i\text{ for all }i\}
```

Sufficiency of a public readout $r_i:X_i\to O_i$ is tested on the entire set of local candidates $X_i$. If $e_i$ factors through this readout, membership in $F_i$ can be decided on the public image.

Write $W_{ij}=\prod_{v\in V_i\cap V_j}D_v$ for the value domain of shared coordinates and $s_{ij}^i:X_i\to W_{ij}$ for the restriction. Use the same shared readout $u_{ij}:W_{ij}\to P_{ij}$ on both sides, and specify $u_{ij}s_{ij}^i=\alpha_{ij}^i r_i$ so that its value is obtained from public information. Define the families of local solutions matched by public values and by actual shared values by

**Equation (20.7)**

```math
\begin{aligned}
M_{\mathrm{pub}}
 &=\{(x_i)\in\prod_iF_i:
      u_{ij}s_{ij}^i(x_i)=u_{ij}s_{ij}^j(x_j)\text{ for all }i<j\},\\
M_{\mathrm{eq}}
 &=\{(x_i)\in\prod_iF_i:
      s_{ij}^i(x_i)=s_{ij}^j(x_j)\text{ for all }i<j\}
\end{aligned}
```

Clearly $M_{\mathrm{eq}}\subseteq M_{\mathrm{pub}}$. We call the public matching **faithful** if $M_{\mathrm{pub}}=M_{\mathrm{eq}}$. Because each local candidate $x_i$ is retained as an element of the preimage of its public value, multiple internal solutions sharing the same public value remain distinct solutions in this set.

**Theorem 20.22 (Faithfulness of shared matching and the affine kernel condition).**
From the primitive conditions of Construction 20.21, one can construct a bijection $F\to M_{\mathrm{eq}}$ by restriction together with its inverse. Consequently, the condition that all global solutions glue uniquely from public matching is that agreement of public values forces agreement of actual shared values.

In particular, suppose each $F_i$ is an affine set over a commutative ring $R$ and the product can be written as $\prod_iF_i=a+\mathop{\mathrm{im}}T$, where $T$ is the block-diagonal matrix of local parameter maps. Let $H$ be the matrix listing the differences of actual shared values, and let $Q$ be the block-diagonal matrix listing the linear public readouts of the respective shared values. When a baseline point $a$ corresponding to a global solution—that is, satisfying $Ha=0$—can be taken, faithfulness of public matching is equivalent to

**Equation (20.8)**

```math
\ker(QHT)\subseteq\ker(HT)
```

**Proof.**
Given $(x_i)\in M_{\mathrm{eq}}$, for each coordinate $v$ choose a patch $i$ containing $v$ and set $x_v=(x_i)_v$. By agreement of shared values, this is independent of the choice of patch. Since each primitive condition $H_\alpha$ can be checked inside its assigned patch, the resulting $x$ belongs to $\Omega_H$. The same argument for each Law shows $x\in F$. Restriction and this amalgamation are mutually inverse, and since every coordinate is covered, gluing is unique.

In the affine presentation, the condition for a family of local solutions $a+Tt$ to pass public matching is $QHTt=0$, and the condition to pass actual matching is $HTt=0$. Hence Equation (20.8) implies that the two coincide. Conversely, if there exists $t$ with $QHTt=0$ and $HTt\ne0$, then $a+Tt$ is a concrete family of local solutions that passes public matching yet does not glue to a global solution. $\square$

In this theorem, containing the support of each primitive condition within a single patch is used to recover the entirety of admissible changes from local data. If a condition spanning across patches is dropped from matching, then even agreement of the shared coordinates themselves may fail to return an admissible candidate. The dependency-closed declaration covers of Chapter 3 and the shared declarations in closed subpresentations of Chapter 11 give constructions satisfying this support condition.

If every $u_{ij}$ is injective on the shared values that actually occur, then public matching is faithful. On the other hand, because inconsistent tuples may already be eliminated by conditions on other patches, injectivity of each individual $u_{ij}$ is not necessary in general. Equation (20.8) captures the condition taking the entire family of local solutions into account.

**Example 20.23 (Evaluation by sums versus matching by components).**
Over a field $k$, suppose two patches share coordinates $x,y$ and each has the local Law $x+y=0$. The public value $r_i(x,y)=x+y$ completely determines the residual of the Law. However, the local solutions $(0,0)$ and $(1,-1)$ both have public value zero, yet do not glue to the same shared coordinates.

If we add the first component to the shared readout, setting $u(x,y)=(x+y,x)$, then $y=(x+y)-x$ is also recovered, so matching becomes faithful. If the candidates for additional publication are the first component or the second component, either single addition suffices, while without any addition the counterexample above remains. This exhibits the difference between the public quantities needed to evaluate local Laws and those needed to match shared values.

## 20.11 Minimal Public Completion and Concrete Examples of Insufficiency

**Setting 20.24 (Available additional readouts).**
Take the public readouts of Construction 20.21 as initial values, and let $\Pi_0$ be a finite set of available additional readouts. Each candidate consists either of a local readout on some patch, or of specifying the same readout to be added on both sides of a shared overlap. Whenever a shared readout is added, its value is also included in the local public values on both sides. Assign a cost $c_j\ge0$ to each candidate $j$.

Choosing a subset $J\subseteq\Pi_0$ yields public maps $r_i^J,u_{ij}^J$ given by the product of the initial values and the added values. The required conditions are both that every $e_i$ factors through $r_i^J$ and that the public matching of Equation (20.7) is faithful. The local candidates and Laws are kept fixed; only readouts are added.

**Theorem 20.25 (Minimal public completion via separating sets).**
Suppose each $X_i$ is given as a finite table, and that the values and equalities of evaluations, shared restrictions, and candidate readouts, as well as membership of evaluation values in $Z_i^{\mathrm{ok}}$, are decidable. Enumerate from the initial public values the following two kinds of failure witnesses:

1. Pairs of local candidates with $e_i(x)\ne e_i(x')$ and $r_i(x)=r_i(x')$.
2. Families of local solutions belonging to the initial $M_{\mathrm{pub}}$ but not to $M_{\mathrm{eq}}$.

For each failure witness $b$, form the set $E_b\subseteq\Pi_0$ of candidates that resolve it: in the first case, include those candidates whose added public values differ on $x$ and $x'$; in the second case, include those candidates that break agreement of the added values on some shared overlap. Then

**Equation (20.9)**

```math
J\text{ is a sufficient public completion}
\quad\Longleftrightarrow\quad
J\cap E_b\ne\varnothing\quad\text{for every }b.
```

Hence the existence of a sufficient completion is equivalent to nonemptiness of $E_b$ for every $b$. When one exists, an inclusion-minimal completion can be constructed, and when nonnegative rational costs are given, a minimum-weight completion can also be constructed by a finite computation. When none exists, a failure witness that remains even after using all candidates can be returned.

**Proof.**
For a pair of the first kind, if $J\cap E_b=\varnothing$, then even after adding $J$ the public values agree while the evaluations differ, so factorization fails. If every pair of the first kind is separated, then any two candidates with different evaluations are distinguished by the augmented public values, so factorization holds by Theorem 20.4.

A family of the second kind is eliminated from public matching if and only if some added shared value disagrees. On the other hand, any family whose actual shared values agree passes matching under every added readout. Therefore the condition for eliminating all families of the second kind coincides with intersecting every $E_b$ of the second kind. This proves Equation (20.9).

If some $E_b$ is empty, that witness $b$ persists under every completion. If all $E_b$ are nonempty, then $J=\Pi_0$ is sufficient. Removing candidates one by one as long as sufficiency is preserved yields an inclusion-minimal completion in finitely many steps. For minimum weight, one enumerates all $2^{|\Pi_0|}$ subsets and compares the costs of the sufficient ones; breaking ties in favor of smaller cardinality ensures that the resulting minimum-cost completion is also inclusion-minimal. Since all table and cost computations are finite, the procedure terminates. $\square$

Here inclusion-minimality means that no single element can be removed from the chosen set. Minimum weight compares costs across all sufficient sets and cannot in general be obtained by deletion alone. If there are no failure witnesses at all, the empty set is a completion of cost zero.

**Proposition 20.26 (Completion algorithm from finite affine presentations).**
Take as input either finite matrices over a field with effective field operations and zero testing, or integer matrices and finitely generated lattices. Give local candidates as affine images, local Laws as affine equations, and local public values and shared readouts as linear maps. Then the sufficiency of each $J$ in Setting 20.24 can be decided by a finite computation, and the same minimization and extraction of failure witnesses as in Theorem 20.25 can be carried out.

**Proof.**
Write the local candidates as $x_{i,0}+\mathop{\mathrm{im}}A_i$ and the public matrix for a chosen $J$ as $R_i^J$, and test local visibility via the kernel inclusion of Theorem 20.19. If the inclusion fails, choose $t$ among the generators of $\ker(R_i^JA_i)$ such that $L_iA_it\ne0$, and return the candidate pair $x_{i,0},x_{i,0}+A_it$.

Solve the local Law equations and determine whether each $F_i$ is empty or, when nonempty, represent it as $a_i+\mathop{\mathrm{im}}T_i$. Over a field this uses Gaussian elimination; over the integers it uses Smith normal form and integer kernel generation from Section 21.12. If any $F_i$ is empty, then both the family of local solutions and the set of global solutions are empty, so there is no gluing failure witness.

If all $F_i$ are nonempty, write their product as $a+\mathop{\mathrm{im}}T$. Letting $Q_J$ be the chosen shared readout matrix, the parameters passing public matching are the solutions of

```math
Q_JHTt=-Q_JHa
```

If this equation is inconsistent, no family passes public matching. If it is solvable, generate all solutions as $t=t_0+Gz$, and test whether actual matching holds for all solutions via

```math
H(a+Tt_0)=0,\qquad HTG=0
```

If the first equation fails, $a+Tt_0$ is a counterexample. If the first holds and the second fails, adding the corresponding column of $G$ to $t_0$ yields a counterexample. Notice that this computation does not assume in advance that a global solution exists.

Applying this test to each $J$ enumerates all sufficient subsets. Because adding readouts increases the power to distinguish evaluations and reduces spurious shared matches, sufficiency is preserved when enlarging $J$. Consequently, if even the full set of candidates fails, no completion exists at all, and the candidate pair or family of local solutions obtained from that test can be returned. The procedure terminates via finitely many matrix computations and subset enumerations. $\square$

**Example 20.27 (Insufficiency even when all candidates are made public).**
Take the local candidates to be $k^2$, the evaluation to be $e(x,y)=y$, and both the initial public value and all available additional candidates to be readouts of the first coordinate. Since $(0,0)$ and $(0,1)$ agree on every candidate while having different evaluations, the corresponding separating set is empty. Having finitely many candidate readouts and being able to construct a sufficient completion are distinct conditions.

[Previous: Chapter 19 — Observation Revision, Invalidation Cones, and Multi-Source Integration](../ch19-observation-revision/) ·
[Monograph Overview](../) · [Notation](../notation/) ·
[Next: Chapter 21 — Repair and Observation](../ch21-repair-and-observation/)
