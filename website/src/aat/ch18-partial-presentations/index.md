---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 18: Partial Presentations, Missing Data, and Open Domains"
heading: "Chapter 18: Partial Presentations, Missing Data, and Open Domains"
eyebrow: "Part VI · Chapter 18"
abstract: "Develops completion fibers of partial presentations with named unobserved slots, compares supervaluation with strong Kleene three-valued evaluation, characterizes required slots and solution quantifiers, and identifies counterexamples that persist under full substructure embeddings. Examines how external constraints affect the existence and uniqueness of repairs."
description: "Chapter 18 of the SHIGURE monograph on Algebraic Architecture Theory: named slots, completion fibers, supervaluation vs. three-valued evaluation, open domains, local exhaustiveness, and repair fibers."
order: 123
llmsLabel: "AAT Ch. 18: Partial Presentations and Open Domains"
sourcePath: "docs/aat/algebraic_geometric_theory/part_6/chapter_18_partial_presentations_and_open_domains.md"
---

Even after individuals are identified, not all values associated with those individuals are necessarily known. Moreover, the conditions for determining an evaluation differ depending on whether only values are unobserved or the carriers of individuals themselves are only partially visible. In this chapter, we first expand a partial presentation over fixed carriers into all of its structural completions and study the evaluations and outputs common to all of them. We then treat counterexamples preserved under extensions that enlarge the carriers, as well as the existence and uniqueness of repairs.

## 18.1 Named Slots and Completion Fibers

**Definition 18.1 (Partial Presentation and Structural Completion).**
Specify a signature from Chapter 1, a carrier for each sort, and fixed-value sorts. The primitive items are the values of operations and quantities, membership in relations and domains, and membership in operation graphs. A **partial presentation** $P$ contains known values, explicit absences, and a set $\Xi$ of unobserved slots with typed names for these items. Each slot $\xi$ has a value domain $V_\xi$, and sharing of values across multiple items may be specified by using the same slot name. Unrecorded items are also retained as variables of completion and are distinguished from explicit absences.

A record specifying the output of a partial operation by a value or a value slot also requires that its input belong to the domain. Undefinedness is not adjoined as a value of the output sort; instead, it is represented by absence from the domain together with absence of all output graph entries for that input. When definedness itself is unconfirmed, the domain and graph items are first retained as unobserved.

The **completion fiber** $\operatorname{Comp}(P)$ is the set of pairs consisting of a structure $A$ on the specified carriers and a slot assignment $z\in\prod_{\xi\in\Xi}V_\xi$ satisfying all records, sharing conditions, typing and reference conditions, and the graph structural axioms of Equation (1.1). In what follows, we write a completion together with its slot assignment simply as $A$, and denote its value at $\xi$ by $z_\xi(A)$. Whenever unobserved items are enumerated, we assign fresh slot names to them as needed.

Mandatory Laws under evaluation are not included among the completion conditions. When additional axioms are imposed to specify a particular class of structures, those axioms are explicitly stated as background conditions and their satisfaction itself is not reused as an evaluation target.

**Example 18.2 (Nonconformance versus Input Inconsistency).**
Consider a presentation on the carrier $\{0,1\}$ with a total operation recorded as $f(0)=1$. The Law $f(0)=0$ is false in every completion, yet completions themselves exist. If this Law were added to the completion conditions, a nonempty family containing nonconforming structures would become empty, making it indistinguishable from an inconsistent input.

If the record $f(0)$ itself is unobserved, then this Law has both completions where it holds and completions that refute it. Evaluating only over the family obtained by inserting the Law into the completion conditions would misclassify an undecided claim as definitely holding.

**Theorem 18.3 (Consistency Decidability for Finite Representations and Minimal Inconsistent Presentations).**
In either of the following representations, nonemptiness of the completion fiber can be decided by a finite computation, and a completion can be constructed whenever it is nonempty:

1. A representation with a finite signature, finite carriers, finite value domains, finitely many slots, and decidable structural constraints.
2. A representation in which a correspondence between primitive coordinates $x$ and structures is specified, and the completion conditions are represented exactly by the following finite affine system over a field or over the ring of integers:

**Equation (18.1)**

```math
x=x_0+Tt,\qquad Cx=d.
```

In the second case, over a field we include effective arithmetic and decidable equality in the input, and over the integers we include finite matrices together with a generating matrix $T$ of the direction lattice.

Under fixed background conditions, if a presentation consisting of finitely many records is inconsistent, an inclusion-minimal inconsistent subpresentation can be extracted. In the affine representation, we assume that the background conditions and each record's conditions are given by finitely many rows, so that removing a record corresponds to deleting its rows within the same representation.

**Proof.**
In the first case, finitely enumerate assignments to all primitive items and slots, and check typing, sharing conditions, known values, explicit absences, and structural axioms. When the set of candidate outputs for a total operation is empty, this check also fails. In the second case, solve $CTt=d-Cx_0$ using Gaussian elimination over a field or the invariant factor decomposition of Lemma 21.24 in Chapter 21 over the integers. Recovering the primitive coordinates and structure from a particular solution is part of the representation specification; if no solution exists, the presentation is inconsistent. Note that requiring an affine representation does not mean replacing general relational constraints by linear constraints.

To minimize, iterate the operation of removing one record from an inconsistent presentation and keeping the deletion whenever the result remains inconsistent. In the finite-table case we test the remaining records, and in the affine representation we remove the rows corresponding to the deleted record and solve, so the same decision procedure applies at every step. Each deletion strictly reduces the finite number of records, so the process terminates. At termination, deleting any single record yields a nonempty completion fiber. Because removing further constraints only enlarges the set of completions, every proper subpresentation is consistent, so the result is inclusion-minimal. If the background conditions themselves are inconsistent, the empty subpresentation is returned. The failed finite search or the contradiction in matrix solving can be retained as evidence for each decision. □

## 18.2 Supervaluation and Three-Valued Evaluation

**Definition 18.4 (Definite Evaluation and Conditional Application).**
Assume $\operatorname{Comp}(P)\ne\varnothing$. The **supervaluation** of a formula $\varphi$ at a fixed input is defined by

**Equation (18.2)**

```math
\operatorname{Val}_P(\varphi)=
\begin{cases}
\mathsf T,&\forall A\in\operatorname{Comp}(P),\ A\models\varphi,\\
\mathsf F,&\forall A\in\operatorname{Comp}(P),\ A\not\models\varphi,\\
?,&\text{otherwise.}
\end{cases}
```

An empty completion fiber is recorded separately as **inconsistent**, rather than assigning both $\mathsf T$ and $\mathsf F$.

For a Law $\ell=(\iota\vdash\chi)$, first fix an application input $\gamma$. If the antecedent $\iota(\gamma)$ is true in all completions, it is **definitely applicable**; if false in all completions, **definitely inapplicable**; if both occur, **mixed applicability**. We further evaluate $\chi(\gamma)$ over the nonempty subfamily of completions where the antecedent holds. A violation of the Law is a completion in which $\iota(\gamma)$ is true and $\chi(\gamma)$ is false, and we keep separate records distinguishing falsity of the antecedent from truth of the consequent upon application.

**Construction 18.5 (Strong Kleene Evaluation from Atomic Formulas).**
At a fixed input, a term reading a known value returns that value, a partial term that is explicitly undefined returns undefined, and a term whose value or definedness is unconfirmed returns undetermined. For an operation application, if the arguments and the corresponding operation entry are all known, evaluate concretely; if any subterm is definitely undefined, the whole term is undefined; otherwise it is undetermined. Even if the same slot appears multiple times, this evaluation stage does not exploit correlations between occurrences.

A binding expression $\mathrm{let}\,z=t\mathrm{\,in\,}s$ is evaluated strictly. If $t$ is definitely undefined, the whole expression is undefined even if $s$ does not use $z$. If $t$ has a known value, substitute that value for $z$ and evaluate $s$; if $t$ is undetermined, the whole expression is undetermined.

An equality atomic formula compares values when both terms are known, returns $\mathsf F$ if either term is definitely undefined, and returns $?$ otherwise. A relational or graph atomic formula returns $\mathsf T$ for a holding record on a known argument tuple, $\mathsf F$ for an explicit absence, and $?$ when unconfirmed. Any atomic formula with an undefined term as an argument evaluates to $\mathsf F$, following the graph expansion of Chapter 1. A definedness atomic formula returns the three values according to whether the term is defined, undefined, or undetermined.

Negation swaps $\mathsf T$ and $\mathsf F$ and fixes $?$. Conjunction returns $\mathsf F$ if any conjunct is $\mathsf F$, $\mathsf T$ if all conjuncts are $\mathsf T$, and $?$ otherwise. Disjunction is defined dually. Existential quantification returns $\mathsf T$ if some input in the carrier yields $\mathsf T$, $\mathsf F$ if all inputs yield $\mathsf F$, and $?$ otherwise; universal quantification is defined dually. This convention is also used on empty carriers. When negation and universal quantification are used, evaluation of the positive formulas of Chapter 1 is extended to this standard classical logic. On infinite carriers, the quantifier rules are semantic definitions and are not claimed to be finite algorithms.

**Theorem 18.6 (Soundness of Three-Valued Evaluation).**
For any nonempty completion fiber, whenever Construction 18.5 returns $\mathsf T$ or $\mathsf F$, the supervaluation takes the same value.

**Proof.**
Whenever a term is determined to have a concrete value or to be undefined, that result is preserved in every completion; this follows by induction on term structure. For a binding expression, use strictness if the bound term is undefined in all completions, and induction on the body with the same substituted value if it is known. Hence definite truth values of atomic formulas are correct in all completions. For conjunction, falsity uses a single false conjunct and truth uses truth of all conjuncts; disjunction and negation are verified similarly. For existential quantification, truth provides a single input that witnesses truth in every completion, while falsity means every input is false in every completion so no completion has a witness. Universal quantification follows dually. □

**Example 18.7 (Three Cases Where Correlation Is Lost).**
In each of the following examples, the completion fiber is nonempty and Construction 18.5 returns $?$, whereas the supervaluation is $\mathsf T$:

1. If $\xi\in\{0,1\}$ is unobserved, each term in the formula $\xi-\xi=0$ is undetermined. Yet the same slot receives a single value in each completion, so the difference is zero in every completion.
2. Over the same carrier $\{0,1\}$, evaluate $\exists x\,(x=\xi)$. For each fixed input $x=0,1$, the equality is undetermined, so three-valued existential quantification is undetermined. In every completion, however, one can choose $x=\xi$, so the formula is true. Quantification creates multiple comparisons against the same unobserved value.
3. Consider a total operation $f$ with a single input and output carrier $\{0,1\}$. If the two entries of its output graph are unobserved, the three-valued evaluation of $G_f(*,0)\vee G_f(*,1)$ is undetermined. Yet totality and single-valuedness couple the two membership values so that exactly one holds in every completion.

**Theorem 18.8 (Read-Once Completeness on Independent Slots).**
Fix a nonempty completion fiber. Suppose a quantifier-free formula is built from atomic formulas and $\neg,\wedge,\vee$, and each slot appears at most once in the entire formula. Suppose the truth value of each atomic formula is determined solely by the values of its designated slots, its three-valued evaluation agrees with its supervaluation, and the slot sets used by distinct atomic formulas are pairwise disjoint. Suppose further that feasible assignments to the slots of the individual atomic formulas can be combined independently, with every product extending to a completion. Then three-valued evaluation and supervaluation agree on the entire formula.

**Proof.**
The set of possible truth values of an atomic formula is $\{1\}$ if definitely true, $\{0\}$ if definitely false, and $\{0,1\}$ if undetermined. By independence, all possible values of disjoint subformulas can be combined freely. Hence the set of possible truth values of a conjunction or disjunction is the image of the Cartesian product of the left and right possible-value sets under the Boolean operation. The condition for this image to be a singleton coincides with the strong Kleene definiteness condition. Negation simply swaps possible values. The conclusion follows by structural induction. □

Completeness of the atomic formulas themselves is a necessary hypothesis. Reading the first item of Example 18.7 as a single atomic formula shows that even without any logical connectives in the formula, the rule that reads undetermined terms verbatim is not complete.

**Proposition 18.9 (Definite Evaluation via Affine Normalization).**
Solve the affine representation of Theorem 18.3 and write the primitive coordinates of the nonempty completion fiber as $x=x_*+Kt$, where $K$ is a basis matrix for the solution space direction over a field, or a generating matrix of the direction lattice over the integers. The supervaluation of an affine system of equations $Bx=e$ can be decided as follows:

- Definitely holds if $Bx_*=e$ and $BK=0$.
- Definitely refuted if $BKt=e-Bx_*$ has no solution.
- Undecided otherwise.

**Proof.**
The first condition is equivalent to holding for all parameter values. The second condition is equivalent to the nonexistence of any completion where it holds. If neither holds, the negation of the second yields a completion where it holds and the negation of the first yields a completion where it fails. Both checks can be performed finitely by Gaussian elimination or integer elimination. □

This computation is performed after normalizing multiple occurrences of the same slot into a single variable and eliminating structural constraints. Unlike applying Construction 18.5 to the raw syntax, it also normalizes $\xi-\xi$ in Example 18.7 to zero.

## 18.3 Quantification of Solutions and Required Slots

**Definition 18.10 (Per-Completion Solutions and Common Solutions).**
Fix a nonempty completion fiber $\mathcal A=\operatorname{Comp}(P)$, a common candidate set $C$, and a validity relation $\mathrm{Valid}(A,c)$. Let $C_A=\{c\in C\mid\mathrm{Valid}(A,c)\}$ be the solution set of each completion, and distinguish the following properties:

**Equation (18.3)**

```math
\begin{aligned}
E&:\ \forall A\in\mathcal A,\ \exists c\in C,\ \mathrm{Valid}(A,c),\\
U&:\ \forall A\in\mathcal A,\ \exists!c\in C,\ \mathrm{Valid}(A,c),\\
G&:\ \exists c\in C,\ \forall A\in\mathcal A,\ \forall d\in C,
          (\mathrm{Valid}(A,d)\leftrightarrow d=c),\\
Q&:\ \exists!c\in C,\ \forall A\in\mathcal A,\ \mathrm{Valid}(A,c).
\end{aligned}
```

**Proposition 18.11 (Hierarchy of Uniqueness and Incomparability).**
We have $G\Rightarrow U\Rightarrow E$, and neither converse holds in general. The properties $U$ and $Q$ are incomparable, and $G$ is equivalent to $U\wedge Q$.

**Proof.**
The common element witnessing $G$ is the unique element of each $C_A$, and $U$ includes nonemptiness of each solution set. On the other hand, if two completions both have solution set $\{0,1\}$, then $E$ holds while $U$ fails. If $C_0=\{0\}$ and $C_1=\{1\}$, then $U$ holds but there is no common solution, so both $G$ and $Q$ fail. If $C_0=\{0,1\}$ and $C_1=\{0,2\}$, then the common solution set is $\{0\}$, so $Q$ holds while $U$ fails. Finally, under $U\wedge Q$, the common solution coincides with the unique solution of each completion, giving $G$; for the converse, picking any completion from the nonempty fiber verifies uniqueness of the common solution. □

**Theorem 18.12 (Slots Required for a Determined Output).**
Fix an output $p:\mathcal A\to Z$ on a nonempty completion fiber. For any two completions with different outputs, define

**Equation (18.4)**

```math
E_{A,A'}=\{\xi\in\Xi\mid z_\xi(A)\ne z_\xi(A')\}
\qquad(p(A)\ne p(A')).
```

A slot set $J\subseteq\Xi$ determines $p$ if and only if $J$ intersects every $E_{A,A'}$. Consequently, the inclusion-minimal sufficient sets are precisely the minimal transversals of this family. If the output is already constant, the empty set is the unique inclusion-minimal sufficient set.

**Proof.**
If $J$ misses some disagreement set, the corresponding two completions agree on $J$ yet produce different outputs. Conversely, if $J$ meets every disagreement set, any two completions agreeing on $J$ have the same output; assigning that common output on the observation image yields a well-defined factorization independent of representatives. Because the condition is equivalent for every $J$, inclusion-minimality also coincides. □

If the empty set appears among the disagreement sets, even all candidate slots together do not determine the output. When $\Xi$ is finite and sufficiency is decidable, enumerating all subsets returns the minimal sets or establishes nonexistence. For the finite tables of Theorem 18.3 one enumerates pairs of completions; for an affine family, linear slots, and an affine output one checks kernel inclusion for difference directions. The latter computation is the same as Theorem 20.19 in Chapter 20. Finiteness of the number of slots alone does not imply decidability for an arbitrary output.

## 18.4 Open Carrier Domains and Local Exhaustiveness

**Definition 18.13 (Full Substructure and Fiber Closure).**
Give an inclusion of structures $\iota:A_0\hookrightarrow A$ by carrier inclusions for each sort, restriction of total operations, pullback of domains and restriction of values for partial operations, and pullback of relations. Assume that values of operations defined on known inputs lie in $A_0$, and that fixed-value sorts are identical. Such an inclusion is called a **full substructure embedding**.

For a reference operation $p:s\to r$ and a set of known individuals $B\subseteq X_r(A_0)$, if

**Equation (18.5)**

```math
p_A^{-1}(B)\subseteq X_s(A_0)
```

holds, we say that the fiber over $B$ is **locally exhaustive**. This is an additional condition on unseen carrier elements and does not follow from completeness of known values alone.

**Proposition 18.14 (Preservation of Positive Formulas and Concrete Counterexamples).**
Along a full substructure embedding, satisfaction of positive existential formulas is preserved forward. If, at a fixed input in $A_0$, the antecedent of a Law holds and its quantifier-free consequent is false, then the same input remains a counterexample in $A$.

**Proof.**
Definedness and values of terms, atomic relations, and equalities are preserved and reflected on known inputs. Inducting over logical connectives and pushing existential witnesses forward along the inclusion gives forward preservation. For quantifier-free formulas, reflection of atomic formulas implies agreement of truth values for the whole formula. Thus truth of the antecedent is preserved and falsity of the consequent is also retained. □

**Example 18.15 (Resolution of a Counterexample by External Existential Quantification).**
Consider the Law $\forall x\,\exists y\,R(x,y)$. Take carrier $X(A_0)=\{a\}$ with empty relation, and $X(A)=\{a,b\}$ with $R_A=\{(a,b),(b,a)\}$. Then $A_0$ is a full substructure, yet the Law is false in $A_0$ and true in $A$. Even when the antecedent holds, if an existential quantifier in the consequent can use external elements, a previous counterexample can be resolved.

**Theorem 18.16 (Agreement of Law Evaluation via Local Exhaustiveness).**
Fix a full substructure embedding. Form the range of each variable by finite unions and nonempty finite intersections of fibers of reference operations over sets of known individuals, imposing Equation (18.5) on every fiber used. Take the input range of a multivariable Law to be the Cartesian product of the variable ranges, and let each existential quantifier range over the range designated for its variable. Assume that the domains and values of operations appearing in terms satisfy the restriction conditions of Definition 18.13. Then the evaluation of positive formulas and the satisfaction of Laws restricted to these ranges agree between $A_0$ and $A$.

**Proof.**
Because reference operations commute with restriction, each designated fiber is identical whether computed inside $A_0$ or in the ambient structure $A$. Finite unions and nonempty finite intersections therefore also coincide, and the empty union is empty in both structures. Hence each variable range and their Cartesian product coincide. Inducting from agreement of terms and atomic formulas, existential quantifiers range over the same set in both structures, so witnesses transport in both directions. Because the input range of the Law also coincides, agreement of the antecedent and consequent at each input applies uniformly across all inputs. □

This condition does not claim that a Law over the entire carrier is determined for arbitrary external extensions. When the input range is the entire carrier, a condition placing the entire carrier inside the known region is required.

For evidence of irreparability, Theorem 11.24 in Chapter 11 provides a different preservation result. If the observed region is a closed subpresentation and the restriction of any globally admissible modification is also locally admissible, then every global repair restricts to a local repair; hence nonexistence of a local repair implies global impossibility. Compatibility with admissible modifications, not merely a concrete counterexample to a Law, is a hypothesis of this inference.

## 18.5 External Constraints and Repair Fibers

**Proposition 18.17 (Adding Constraints and Free Parameters).**
Let $S$ be a repair solution set inside a candidate set $C$, and let $S'=S\cap B$ be obtained by adding an external condition $B\subseteq C$. This addition never creates new solutions and preserves the property of having at most one solution, though unique existence need not be preserved.

Conversely, adjoining a nonempty set $T$ as an independent free parameter yields a repair set $S\times T$ whose nonemptiness is equivalent to that of $S$. If $S$ is nonempty and $T$ has at least two elements, the extended set no longer has at most one solution.

**Proof.**
Since $S'\subseteq S$, every element of $S'$ lies in $S$ and any two distinct elements of $S'$ remain distinct in $S$, giving the stated directions for existence and at-most-one uniqueness. Adding the condition $c=1$ to $S=\{0\}$ produces the empty set, losing unique existence. For the Cartesian product, choosing any element of $T$ lifts an element of $S$, while the converse follows by projection; one element of $S$ paired with two distinct elements of $T$ yields two distinct extended solutions. □

**Theorem 18.18 (Image of Restriction and Unique Repairs).**
Suppose a restriction map $r$ from a global repair set $S_F$ to a local repair set $S_C$ is defined from primitive operations and admissibility rules. A unique global repair exists if and only if $\operatorname{im}r$ is a singleton $\{c\}$ and its fiber $r^{-1}(c)$ is a singleton. In particular, even when a local repair is unique, existence of a lift and uniqueness of the fiber must each be checked separately.

When a finite affine representation $S_F=\{p\mid Mp=b\}$, a linear restriction $R$, and a particular solution $p_*$ are given, the image and the direction of every nonempty fiber are

**Equation (18.6)**

```math
\operatorname{im}r=Rp_*+R(\ker M),\qquad
\text{fiber direction}=\ker M\cap\ker R.
```

Given effective arithmetic and decidable equality over a field, or finite matrix representations over the integers, the image, lifting, and uniqueness can all be checked by a finite computation.

**Proof.**
Partitioning $S_F$ into disjoint fibers indexed by the image of $r$ yields a bijection between $S_F$ and $\coprod_{c\in\operatorname{im}r}r^{-1}(c)$. This disjoint union is a singleton if and only if both the index set and the unique fiber are singletons.

Because the full solution set of the affine system is $p_*+\ker M$, applying the linear restriction yields the formula for the image. The difference of any two solutions with the same restriction lies in $\ker M\cap\ker R$, and conversely adding any element of $\ker M\cap\ker R$ to a solution keeps it in the same fiber. A base solution, kernel, image, and lift to a specified restriction value can be constructed by Gaussian elimination or integer elimination. □

The common-candidate sufficiency of Chapter 20 can be applied using the completion fiber obtained here as its input family. Using the repair equations of Chapter 21, the effect of unobserved directions on judgments or concrete repairs can be tested via kernel conditions. In the next chapter, we study which evaluations and computational results can be preserved when a partial presentation itself is appended to or revised.

[Previous Chapter: Occurrence Identity and Observation Vocabulary](../ch17-occurrence-identity/) ·
[Table of Contents](../) ·
[Next Chapter: Observation Revision, Invalidation, and Multi-Source Integration](../ch19-observation-revision/)
