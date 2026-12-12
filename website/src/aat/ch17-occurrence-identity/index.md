---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 17: Occurrence Identity and Observation Vocabulary"
heading: "Chapter 17: Occurrence Identity and Observation Vocabulary"
eyebrow: "Part VI · Chapter 17"
abstract: "Constructs minimal functional closures, sound quotients preserving usage-context evaluations, and minimal auxiliary attributes for separating and identifying occurrences across multi-sorted partial operational records."
description: "Chapter 17 of the SHIGURE monograph on Algebraic Architecture Theory: primitive occurrence systems, functional equivalence, usage-context quotients, and minimal auxiliary attribute ranges."
order: 122
llmsLabel: "AAT Ch. 17: Occurrence Identity and Observation Vocabulary"
sourcePath: "docs/aat/algebraic_geometric_theory/part_6/chapter_17_occurrence_identity_and_observation_vocabulary.md"
---

A single individual may appear in multiple places, and the same name may be used for different individuals. How far occurrences passed through operations are identified changes which quantities can subsequently be read and which Laws can be evaluated. In this chapter, we generate identifications from occurrence records, construct quotients that preserve the evaluations in use, and build auxiliary attributes that realize them.

We extend the operational congruence relations of Chapter 9 to multiple sorts, partial operational records, explicit absences, and partial evaluations. The identification of records and the choice of a structure filling in unrecorded parts are separate stages; the latter is treated in Chapter 18.

## 17.1 Primitive Occurrences and Functional Identification

**Definition 17.1 (Primitive Occurrence System).**
Fix a signature $\Sigma$ from Chapter 1. A **primitive occurrence system** $\mathcal E$ consists of a small set of occurrences $E_s$ for each sort, identification requests $\mathscr R_s\subseteq E_s^2$, and the following typed records:

- Output records $G_e^+\subseteq E_{s_1}\times\cdots\times E_{s_n}\times E_t$ for operations, partial operations, and quantities.
- Holding and absence records $r^+,r^-$ for relations, holding and absence records $D_p^+,D_p^-$ for the domains of partial operations, and absence records $G_e^-$ for output tuples.
- The value set $E_v=V_v$ for each fixed-value sort $v$. Distinct fixed values are never identified.

The inputs of output records are also included in the domain-holding records. Neither the existence nor the absence of an output is imposed on unrecorded inputs. Even for names declared as total operations, we do not require at this stage that outputs be recorded for all inputs. For relations and domains, there may be tuples for which neither holding nor absence is recorded.

A family of equivalence relations $\theta=(\theta_s)_s$ is **functional** if, for any two output records of the same operation name,

**Equation (17.1)**

```math
(\boldsymbol x,y),(\boldsymbol x',y')\in G_e^+,
\quad x_i\mathrel{\theta_{s_i}}x_i'\ (1\le i\le n)
\quad\Longrightarrow\quad y\mathrel{\theta_t}y'
```

holds. Separation of fixed values and consistency with absence records are checked separately from this functionality condition.

**Theorem 17.2 (Minimal Functional Closure and Record Conflicts).**
There exists a smallest functional family of equivalence relations $\theta^{\min}(\mathcal E)$ containing $\mathscr R$. Taking the images of positive records on the quotient occurrence sets makes the record of each operation single-valued.

The necessary and sufficient condition for this quotient record to distinguish fixed values and not conflate holding records with absence records is the following pair of conditions:

1. $\theta^{\min}_v$ is equality on every fixed-value sort $v$.
2. For each relation, domain, and operation graph, no positive record tuple and negative record tuple are componentwise equivalent under $\theta^{\min}$.

If either of these fails, no functional identification containing the requests can resolve the conflict.

**Proof.**
The intersection of functional families of equivalence relations preserves Equation (17.1). Since the total relation family is functional, we may take the intersection of all functional families containing the requests; this is the smallest such family. If two positive output records share the same input in the quotient, Equation (17.1) places both outputs in the same quotient class.

Conflicts among fixed values and between positive and negative records in the quotient are detected precisely by the two conditions. Because any functional identification contains the minimal family, pairs already merged into the same class cannot be separated again. Conversely, if the two conditions hold, the quotient record of the minimal family itself satisfies them. □

This theorem establishes single-valuedness and consistency of records. For example, if a total operation is declared from a nonempty input carrier to an empty output carrier, the two conditions may still hold when there are no output records, yet no extension to a total structure exists. The existence of extensions incorporating totality is decided by the completion conditions of Section 18.1.

**Proposition 17.3 (Finite Closure and Conflict Derivation Sequences).**
Suppose that the sorts, operation names, and records are finite, and that each occurrence set—including fixed-value sorts—is finite with decidable equality. Then the minimal functional closure and the two conditions of Theorem 17.2 can be decided by a finite computation. Whenever a conflict occurs, a finite derivation sequence from the requests to that conflict can be returned.

**Proof.**
Start from the requests, take the equivalence closure, add output pairs of any two records whose inputs have become equivalent, and take the equivalence closure again. Each time a new pair is added, a subset of the finite set $\coprod_s E_s^2$ strictly increases, so the process terminates. Every pair added at any stage belongs to every functional upper bound, and at termination the relation is functional, so it coincides with the minimal family. For each added pair, record whether it came from a request, reflexivity, symmetry, transitivity, or the specific output records and input pairs used. Tracing this record backward from a conflicting positive/negative tuple or distinct fixed values yields a finite derivation sequence. □

## 17.2 Usage Contexts and Sound Quotients

**Definition 17.4 (Usage-Context Equivalence and Sound Identification).**
Specify a family $\mathcal V_s$ of admissible evaluation contexts taking a single occurrence of sort $s$. Each context $c$ has a specified domain $D_c\subseteq E_s$ and an evaluation $c:D_c\to Z_c$ into a fixed-value set. Adjoining a new value $\bot_c$ representing undefinedness gives a total map $\widehat c:E_s\to Z_c\amalg\{\bot_c\}$, and we define

**Equation (17.2)**

```math
x\approx_{\mathcal V,s}y
\quad\Longleftrightarrow\quad
\forall c\in\mathcal V_s,\quad \widehat c(x)=\widehat c(y).
```

Thus equivalent occurrences agree not only in evaluated value but also in definedness.

For a **sound identification** by a family of equivalence relations $\theta$, we require:

1. $\theta$ contains the identification requests and satisfies Equation (17.1), separation of fixed values, and consistency of positive and negative records.
2. The operation domains and relations to be preserved and reflected are specified in advance as a family of subsets of typed product sets. Each such subset $Q$ descends to a subset $\bar Q$ on the quotient satisfying $Q=q^{-1}(\bar Q)$ for the product quotient map $q$.
3. Every usage context can be evaluated on the quotient record, and preserves and reflects definedness and values along the quotient map $q_s$; that is, $D_c=q_s^{-1}(D_{\bar c})$ and $c=\bar c q_s$ hold on the domain.

Unrecorded items are not treated as false by default. We distinguish the case where the entire domain required in item 2 is given from the case where only holding and absence records are given. Moreover, when contexts are specified by terms or formulas, item 3 is a condition on the result of evaluating that syntax on the quotient.

Every sound identification necessarily satisfies

**Equation (17.3)**

```math
\theta^{\min}(\mathcal E)\subseteq\theta
\subseteq\approx_{\mathcal V}.
```

For general records, however, this inclusion alone does not imply domain consistency or agreement of syntactic evaluation. Next, we give a class in which these follow from primitive operations.

**Setting 17.5 (Context Closure Including Domains).**
Suppose that on the occurrence sets there is an actual partial map $e:D_e\to E_t$ for each recorded operation, and that the truth values of its domain and of all relations are specified for all inputs. Suppose that the positive and negative records for domains and relations agree with these tables, and that item 2 of Definition 17.4 requires preserving and reflecting all of them. Take the positive output records of each operation to be the entire graph of $e$, and impose no explicit absence of output tuples, so $G_e^-=\varnothing$. For total operations, $D_e=\prod_i E_{s_i}$. Fixed-value sets for quantities are also specified.

Include the following among the basic usage contexts:

- For the truth value of each domain and relation, the readout obtained by varying one coordinate and fixing the remaining coordinates to arbitrary occurrences.
- Readouts of quantities with the remaining arguments fixed, and the identity readout on fixed-value sorts.
- Readouts of the evaluations to be preserved in the problem.

Form $\mathcal V$ by finitely iterating the operation of substituting a single type-compatible operation and fixing its remaining arguments to arbitrary occurrences. A composite context is undefined whenever the substituted operation is undefined. Terms and quantifier-free formulas to be evaluated are built from these primitive readouts. When quantifiers are used, we require that the quotient map surjects onto the entire separately specified quantification range so that the same induction for preservation and reflection applies.

**Theorem 17.6 (Maximum Quotient from Context Closure).**
The relation $\approx_{\mathcal V}$ obtained in Setting 17.5 is a family of congruence relations preserving operation outputs, domains, relations, and fixed values, and it preserves and reflects the specified context evaluations to the quotient. In this class, a sound identification exists if and only if

**Equation (17.4)**

```math
\theta^{\min}(\mathcal E)\subseteq\approx_{\mathcal V}.
```

When this holds, $\approx_{\mathcal V}$ is the coarsest sound identification. The collection of all sound identifications is given by the families of operational congruence relations satisfying Equation (17.3).

**Proof.**
Replace one coordinate of an equivalent input tuple. Because the domain readout with the remaining arguments fixed is a basic context, definedness of the operation does not change. When both outputs are defined, for any output context $c$, the context obtained by substituting that operation into $c$ lies in $\mathcal V$, so $\widehat c$ agrees on both outputs. Hence the outputs are also context-equivalent. Replacing finitely many coordinates in turn gives operational congruence. Applying the same argument to relation truth readouts yields preservation and reflection of relations. The identity readouts on fixed values prevent distinct values from being identified.

Define the quotient operations $\bar e$ and relations via representatives. By the above, they are well-defined independently of representatives, and we take the quotient operation graph to be the graph of $\bar e$. Positive output records map into this graph, and since $G_e^-=\varnothing$, there are no conflicts with negative graph records. Induction on term structure establishes correspondence of domains and outputs. Equations are treated as evaluations comparing fixed values, relational atomic formulas as the specified truth readouts, and we induct over logical connectives as well. If equality of occurrences themselves or membership truth in an operation graph is to be preserved as an evaluation, the readouts of each of its coordinates are also included among the basic contexts; without including them, we do not conclude that the quotient map reflects them. For quantifiers, surjectivity onto the specified range allows lifting witnesses from the quotient back to the original structure to establish reflection.

Every sound identification satisfies Equation (17.3). Conversely, if Equation (17.4) holds, the context equivalence constructed above itself contains the requests and satisfies all structural conditions. Finally, any operational congruence finer than context equivalence also preserves agreement of domains and relations and admits the same syntactic induction. The classification and maximality follow. □

Specializing to a single sort, a total unary operation $T$, and an observation $o$, the domain readout is constant and the usage contexts are generated by $o\circ T^n$. Thus we recover the classification of operational congruence relations in Theorem 9.5. For example, for $E=\{a,b\}$, $T(a)=T(b)=a$, and $o\equiv 0$, context equivalence is the total relation, yielding a quotient to a single point.

When explicit absences of output tuples are imposed, Equation (17.4) alone is not sufficient. Take $E=\{a,b\}$ and $T=\operatorname{id}_E$, with positive graph records $\{(a,a),(b,b)\}$, negative records $\{(a,b),(b,a)\}$, and requests $\mathscr R=\{(a,b)\}$. Reading only the domain and a constant evaluation gives $\theta^{\min}=\approx_{\mathcal V}=E^2$, yet the positive and negative graph records collide in the quotient. Because $G_T^-\ne\varnothing$, this system does not belong to Setting 17.5.

Furthermore, if the entire complement of the positive graph is taken as negative records, then each occurrence in the image of an operation must form a singleton equivalence class. Indeed, identifying $y=e(\boldsymbol x)$ with a distinct $y'$ causes the positive record $(\boldsymbol x,y)$ and the negative record $(\boldsymbol x,y')$ to collide. This condition is strictly stronger than an ordinary operational quotient, which can identify distinct outputs of an operation.

**Example 17.7 (A Partial Record with No Coarsest Quotient).**
On $E=\{a,b,c\}$, give a partial operation record $p(a)=a$ together with the record that $p$ is undefined at $b$. Leave definedness at $c$ unrecorded, take the usage contexts to consist solely of a constant readout, and let the requests be empty.

Both $\{a,c\}\mid\{b\}$ and $\{a\}\mid\{b,c\}$ are quotients preserving the records and the constant evaluation. However, the equivalence relation containing both is the total relation, which conflates domain holding with explicit absence. Hence no coarsest sound identification exists. In this example, neither a domain specified on all inputs as in Setting 17.5 nor context closure containing its domain readout is provided.

Even for a total operation, imposing partial graph absences produces the same phenomenon. Let $E=\{a,b,c\}$, $T=\operatorname{id}_E$, take the full graph as positive records, and let $G_T^-=\{(a,b)\}$ be the negative record, with empty requests and a constant evaluation. Both partitions above preserve the operation and the positive and negative records, whereas the total relation containing both causes the positive record $(a,a)$ and the negative record $(a,b)$ to collide. Thus no coarsest sound identification exists in this case either.

**Proposition 17.8 (Decidability for Finite Contexts and Separating Contexts).**
Assume the finiteness and decidable-equality conditions of Proposition 17.3, and assume that the structural conditions and preservation/reflection of context evaluations can be decided for any candidate equivalence relation. Then the set of all sound identifications, whether one exists, and whether a coarsest one exists can all be determined by a finite computation. In Setting 17.5, if the context family is generated from finitely many basic readouts, each readout can be evaluated, and equality in its codomain $Z_c$ is decidable, then context equivalence and separating contexts can be constructed by iterative refinement.

**Proof.**
In the general case, enumerate all equivalence relations on the finite set of each sort and check the conditions of Definition 17.4. Among the remaining finite family, if one element contains all others, it is the coarsest. For each rejected candidate, record an unsatisfied identification request, a fixed-value conflict, conflicting positive and negative records, a functionality violation, a violation of preservation/reflection of a specified subset, or a context and input pair with differing evaluations. If all candidates are rejected, this finite check record witnesses nonexistence. Evaluation checks are provided either by including finitely many contexts in the input or by the finite generation procedure below.

In Setting 17.5, form the initial partition by the definedness and values of the basic readouts. For each partial map obtained by fixing all but one coordinate of an operation, treating undefinedness as an independent value, refine the input partition by the inverse image of the current output partition. The number of strict refinements is bounded by the number of occurrences. Every distinction introduced at any stage is explained by a basic context or an operation substitution into one. On the other hand, context-equivalent pairs are never separated at any stage. Since the relation at termination is an operational congruence preserving the basic readouts, induction on context structure shows that it preserves all contexts. Therefore the terminal partition is precisely context equivalence, and separating contexts can be extracted from the refinement log. □

For example, let $E=\{a,b,c\}$, $T(a)=a$, $T(b)=c$, $T(c)=c$, and $o(a)=o(b)=0$, $o(c)=1$. The partition induced by the basic observation $o$ is $\{a,b\}\mid\{c\}$, and a single refinement separates $a$ and $b$. The separating context is $o\circ T$, after which the partition stabilizes.

## 17.3 Minimal Value Ranges of Auxiliary Attributes

**Setting 17.9 (Initial Readouts and Two Completion Problems).**
To an initial readout $p_s:E_s\to W_s$, we adjoin an auxiliary attribute $a_s:E_s\to U_s$.

In the evaluation-separation problem alone, we require only that occurrences identified by the product readout be context-equivalent and that requested pairs share the same product readout. In the sound individual-identification problem, we additionally impose all structural conditions of Definition 17.4. In both problems, the initial readout $p_s$ itself is retained.

**Theorem 17.10 (Minimal Attribute Range for Evaluation Separation).**
Suppose $\mathscr R_s\subseteq\ker p_s\cap\approx_{\mathcal V,s}$. The minimal codomain cardinality of an auxiliary attribute satisfying evaluation separation alone is

**Equation (17.5)**

```math
\kappa_s=\sup_{w\in\operatorname{im}p_s}
  \left|p_s^{-1}(w)/\!\approx_{\mathcal V,s}\right|.
```

For an empty image we set $\sup\varnothing=0$ and allow the empty attribute from the empty set to the empty set. The axiom of choice is used for cardinality comparisons of infinite sets and for choosing injections on each fiber.

**Proof.**
Representatives of distinct context-equivalence classes sharing the same $p_s$-value must receive distinct attribute values, so the cardinality of each fiber quotient is a lower bound. Take a set $U_s$ of cardinality $\kappa_s$ and choose an injection from each fiber quotient into $U_s$. Defining the attribute of an occurrence to be the image of its equivalence class yields $\ker(p_s,a_s)=\ker p_s\cap\approx_{\mathcal V,s}$. This contains the requests, separates evaluations, and achieves the lower bound. The same claim holds for an empty image. □

**Theorem 17.11 (Realization of Sound Identification and Simultaneous Optimization).**
Fix a sound family of equivalence relations $\theta$ satisfying

**Equation (17.6)**

```math
\theta^{\min}(\mathcal E)\subseteq\theta
\subseteq\ker p\cap\approx_{\mathcal V}.
```

The minimal codomain cardinality of an attribute realizing $\ker(p_s,a_s)=\theta_s$ is

```math
\kappa_s(\theta)=\sup_{w\in\operatorname{im}p_s}
  |p_s^{-1}(w)/\theta_s|.
```

Every sound product readout arises in this way. If, in addition to the finite-decidability conditions of Proposition 17.8, $p_s$ can be evaluated and equality in $W_s$ is decidable, then when a solution exists an optimal tuple of cardinalities together with an attribute realizing it can be returned by a finite computation. When no solution exists, the check record of Proposition 17.8 augmented with initial-readout mismatches can be returned.

**Proof.**
For a fixed $\theta$, as in Theorem 17.10, it is necessary to distinguish the $\theta_s$-classes within each fiber, and sufficient to inject each quotient into the same codomain. The resulting kernel is precisely $\theta$, preserving its soundness. Conversely, the kernel of any sound product readout satisfies Equation (17.6) and Definition 17.4.

In a finite system, enumerate the sound families and retain only those satisfying $\theta_s\subseteq\ker p_s$. For each family eliminated by this check, record a pair with $x\mathrel{\theta_s}y$ and $p_s(x)\ne p_s(y)$. Compare the tuples $(\kappa_s(\theta))_s$ obtained from the surviving families. One may retain all tuples minimal under the componentwise order, or minimize with respect to a specified comparable cost. One does not extract separate minima for different sorts from different equivalence families and conclude that they are simultaneously achievable by a single family. Since only finitely many families and finitely many cardinalities are compared, the computation terminates. When all families are eliminated, the finite check record witnesses conflicts with soundness or with the initial readout. □

**Example 17.12 (Two Values for Evaluation, Three Values for Operation Preservation).**
On a single sort with $E=\{a,b,c,d\}$, specify a total operation $T$, an initial readout $p$, and an observation $o$ by the following table. Give the outputs of the operation as positive records with no explicit absences, and take the evaluation contexts to be all $o\circ T^n$ ($n\ge 0$).

| Occurrence | $T$ | $p$ | $o$ |
| --- | --- | --- | --- |
| $a$ | $a$ | 0 | 0 |
| $b$ | $c$ | 0 | 0 |
| $c$ | $c$ | 1 | 0 |
| $d$ | $d$ | 0 | 1 |

The context-equivalence classes are $\{a,b,c\}$ and $\{d\}$. Because these two classes appear in the fiber $p=0$, Equation (17.5) yields 2 for evaluation separation alone.

On the other hand, if a quotient preserving the operation and retaining the initial readout sets $a\sim b$, then $T(a)=a\sim c=T(b)$, contradicting $p(a)\ne p(c)$. Meanwhile $d$ is separated from $a,b$ by $o$. Hence three attribute values are required on $p=0$. Setting $a\mapsto 0, b\mapsto 1, c\mapsto 0, d\mapsto 2$ makes the product readout injective and achieves soundness with three values.

If we further add the request $\mathscr R=\{(a,b)\}$, then $\mathscr R\subseteq\ker p\cap\approx_{\mathcal V}$ holds, yet the minimal functional closure forces $a\sim c$. Therefore no sound identification retaining the initial readout exists. Both a procedure that checks only the requested pairs and a procedure that reuses the evaluation-separation formula as the minimum for operation preservation fail on this example.

## 17.4 Distinguishing Aliases, Transformations, and Interpretations

**Example 17.13 (Passed Aliases versus Transformed Values).**
Suppose occurrences $x,x'$ read the same quantity $0$, and operation records correspond as $T(x)=y$ and $T(x')=y'$. Requesting $x\sim x'$ generates $y\sim y'$ via functional closure; this is an identification propagating an input alias to the output. Conversely, if a pre-transformation occurrence $u$ has quantity $0$ while the transformed occurrence $T(u)$ has quantity $1$, any identification preserving the quantity readout must separate them. The mere fact of being connected by a transformation is not an identification request.

When the same symbol $x$ takes different evaluations under two interpretations, we form occurrences $(i,x)$ tagged with the interpretation index $i=0,1$. For instance, if the quantity is $0$ under one interpretation and $1$ under the other, a readout of the symbol name alone cannot distinguish them, whereas adjoining the tag as an auxiliary attribute separates them. The necessity of this tag follows not from the shape of the name, but from the disagreement of fixed evaluation contexts.

Even after individuals and value types are determined by a sound quotient, unrecorded operation inputs and unconfirmed relations may remain. In the next chapter, we retain them as named slots and study evaluations that are determined uniformly across all completions. Observation sufficiency and minimal public completions on the resulting family of candidates connect to Chapter 20.

[Previous Chapter: Diagnostic Families and Obstruction Comparison](../ch16-diagnostic-families/) ·
[Table of Contents](../) ·
[Next Chapter: Partial Presentations, Missing Data, and Open Domains](../ch18-partial-presentations/)
