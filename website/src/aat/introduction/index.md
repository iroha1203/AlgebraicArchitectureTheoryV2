---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Introduction — AAT Monograph (SHIGURE)"
heading: "Introduction"
eyebrow: "Front Matter · Introduction"
abstract: "An overview of Algebraic Architecture Theory (AAT): its central questions, the role of Laws, Atom vocabularies, and models, the bridge from semantics to algebraic geometry, and a roadmap of the seven-part monograph."
description: "Introduction to the SHIGURE monograph on Algebraic Architecture Theory (AAT): fundamental questions, semantics-to-geometry bridge, and seven-part structure."
order: 101
llmsLabel: "AAT Introduction (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/introduction.md"
---

Algebraic Architecture Theory (AAT) is a pure mathematical theory that starts from structures consisting of states, operations, and relations together with the rules they are required to satisfy, and investigates what realizations and changes are possible. At its center lies the question: *what can be changed while preserving what?* Reorganizing internal states while preserving an observable total, or repairing an inconsistency without modifying a fixed part, are concrete instances of this question.

In this monograph, we collect all objects and changes satisfying given conditions and study the structure of that entire space. From this structure we derive the possibilities of change, the obstructions preventing repair, the information required for judgment, and methods for assembling the whole from local records. The arc running through all seven parts begins with a language for describing individual objects, moves to algebra and geometry for families of objects and changes, and proceeds to observation and reconstruction.

## Roles of Laws, Atom Vocabularies, and Models

When posing a question, one first chooses the rules to be preserved—the **Laws**. Examples include "the total does not change before and after an operation" or "reading an updated value yields the specified value." To state these Laws and test whether they hold, one specifies the necessary kinds of states (sorts), operations, relations, and quantities. In the mathematical definition, these sorts and operations are declared first, and the inputs and satisfaction conditions of Laws are then written as formulas over them.

A common format for such descriptions is provided by the **Atom vocabulary**. It specifies what counts as a single fact, together with its kind, name, reference target, and value type. For instance, it distinguishes the declaration "there exists a read operation" from the evaluation fact "reading a given state yielded a certain value." Using a common vocabulary makes it possible to compare corresponding operations and facts across different objects.

A **model** assigns concrete sets to the declared sorts, maps to the operations, and subsets to the relations, and satisfies the required Laws. A map specifying which values are read from the structure of a model is called an **observation**. What is read is chosen according to the Laws under investigation and the desired output.

Maps comparing models are required to preserve operations and relations. For partial operations defined only on part of the input, their input domain is also required to be preserved. These are the **morphisms** studied in this monograph; in comparisons with a specified observation, morphisms are also required to preserve that observation. A morphism may identify several states into one or embed them into part of another state set. By making explicit what is preserved, changes between different structures are treated in a single language. These definitions are given in [Chapter 1](../ch01-atoms-laws-theories/) and [Chapter 2](../ch02-models-and-morphisms/).

## Seeing the Space of Realizations and Changes through a Ledger Example

Consider a ledger that holds a balance as a single value, and a split ledger that holds it across two values. Taking values in a commutative ring $R$, let the state of the split ledger be $(b,c)\in R^2$, with public total $p(b,c)=b+c$. Let `apply` denote the operation that adds an amount $u$, and `compact` the operation that redistributes the internal split according to an input $t$. The two Laws to preserve are that `apply` increases the total by $u$, and `compact` leaves the total unchanged.

Fixing the state coordinates and the reading $p$, and choosing the increments added from the inputs to be $R$-linear, the operations satisfying these Laws can be written using coefficients $\lambda,\mu\in R$ as

```math
\begin{aligned}
\operatorname{apply}(b,c;u)
  &=(b+\lambda u,\ c+(1-\lambda)u),\\
\operatorname{compact}(b,c;t)
  &=(b+\mu t,\ c-\mu t).
\end{aligned}
```

After `apply`, the total becomes $b+c+u$; after `compact`, the total remains $b+c$. When $\lambda=1$, the entire added amount goes into the first component; when $\lambda=0$, it all goes into the second. Taking the total $p$ is a morphism sending the split ledger's `apply` to the single ledger's addition, and `compact` to the identity operation that leaves the state unchanged.

Choosing a single pair $(\lambda,\mu)$ determines concrete ledger operations. Varying the coefficients over all values yields the entire space of Law-satisfying choices in this setting. Moreover, examining the maps that preserve the reading and operations reveals how different choices can be compared. In [Example 8.7](../ch08-constrained-changes-and-completions/#82-candidate-generation-and-constrained-change-families), the reading $p$ is also varied, and this entire space is constructed including all linear comparisons.

This example also illustrates the mechanism by which preservation of individual operations extends to preservation of iterated executions. Because the total relation is preserved at each step of `apply` and `compact`, it can be tracked through any finite combination of operations. [Theorem 2.6](../ch02-models-and-morphisms/#24-extension-of-preservation-to-all-operation-words) proves this principle for finite sequences of named unary operations and extends it to partial operations and translations of operations.

## Why Use Algebra and Geometry

If we write $(\lambda_1,\lambda_2)$ for the distribution coefficients of the added amount $u$ in the ledger, the Law requiring the total to increase by $u$ becomes the equation $\lambda_1+\lambda_2=1$. The pair $(\lambda,1-\lambda)$ above parametrizes all solutions of this equation by a single coefficient $\lambda$.

In this way, when realizations and changes are represented by parameters, Laws become conditions satisfied by those parameters. Whenever they can be expressed by polynomial equations, the totality of coefficients satisfying the conditions can be treated as a geometric object defined by equations. A single choice of coefficients represents a single realization, and a family obtained by varying the coefficients represents a variation of realizations. This is the basic idea by which the monograph moves from algebra to geometry.

This representation allows several questions to be extracted from the same equations: Does a solution exist? In which directions can a solution be moved? Can it be corrected while holding a specified part fixed? Do locally obtained solutions assemble into a global solution? From Part II onward, such questions are formulated over families of realizations and changes. We also construct comparisons that read the original objects and morphisms back from their geometric representations, verifying what the representation preserves.

Furthermore, the maps between objects are themselves part of the overall structure. A **category** treats objects and morphisms between them together with identities and composition. Collecting only the invertible morphisms—that is, comparisons by isomorphisms—yields a **groupoid**. In this monograph, general morphisms are used for changes and their composition, while isomorphisms are used to identify different representations of the same structure or different repairs. This allows existence of solutions, relations among distinct solutions, and symmetries remaining at each solution to be studied together.

## Four Questions and Destinations

Using this language and geometry, the monograph addresses four questions.

**1. Under specified conditions, what changes are possible?**
Specifying a source object, a fixed part that must not be moved, admissible rules of change, and evaluation conditions to be satisfied determines the totality of changes meeting those requirements. In the ledger example, this corresponds to specifying how totals are read and updated and then finding all possible coefficients and comparison maps. Parts II–III treat this totality as a family over commutative coefficient rings and study composition of changes, classification up to isomorphism, and selection of representatives.

**2. Can an inconsistency be repaired within an admissible scope of corrections?**
Given a failure of a Law or an inconsistency of local data, we seek corrections that preserve the fixed part. Part IV constructs the admissible corrections from the initial structure and conditions, and investigates the existence of repairs, identifications between repairs, and the degrees of freedom remaining after repair. Inconsistencies that cannot be removed by any admissible correction are represented as **obstructions** preventing repair.

The conditions for passing from local repairability to global repairability also arise here. Moreover, interference between simultaneous changes and the lifting of a current realization to specified future requirements are treated in [Chapter 12](../ch12-deformations-and-obstructions/). Repairs and obstructions serve as tools for analyzing the entire space of possible changes in detail.

Part V then compares structures under changes of readings and coefficients, connecting diagnostic results to actual obstructions and leading into the observation questions of Part VI.

**3. What and how much must be observed for judgment and repair?**
Deciding whether a repair exists, computing a concrete correction value, and selecting a single solution may require different information. Part VI starts from the input individuals and partial records and investigates which observations are sufficient for the desired output.

[Chapter 17](../ch17-occurrence-identity/) groups raw occurrences into individuals compatible with operations and evaluations, and constructs auxiliary attributes needed to distinguish them. [Chapter 18](../ch18-partial-presentations/) constructs full completions from presentations containing unobserved entries and explicit absences, and studies definite evaluation, uniqueness of solutions, and necessary slots. When carriers are only partially visible, agreement of evaluations is proved from local coverage of reference fibers and conditions on formulas. [Chapter 19](../ch19-observation-revision/) separates appending from revising records and determines invariant regions from dependencies including structural constraints. For multi-source records, it constructs higher-order structural conflicts and minimal supporting items that sustain a conclusion after verification.

[Chapter 21](../ch21-repair-and-observation/) fixes the input family, known information, and admissible corrections, and separates the information determining the remaining obstruction from the data used to compute a correction (the right-hand side of the correction equation). On this basis it treats the number of additional queries, expansion of the admissible repair scope, adaptive selection of the next query based on answers, and per-query costs.

In [local visibility across admissible changes (Chapter 20)](../ch20-observation-sufficiency/#209-local-visibility-across-all-admissible-changes), we distinguish public information that allows local Laws to be evaluated across all admissible changes from shared information required to glue separate local solutions, and construct minimal completions of missing readings. In integer repair, for example, solvability of $2h=v$ is determined by parity alone, whereas a concrete solution requires the value of $v$. Furthermore, overwriting an operation alters dependence on unknown inputs differently from correcting an existing operation, so the edges actually replaced and the observation cost are analyzed jointly.

**4. Can the objects and the space of solutions be assembled from local records?**
Part VII starts from local tables recording operation inputs and outputs, quantity values, and truth values of relations. [Chapter 22](../ch22-reconstruction-from-local-models/) considers a collection of all finite tables whose entries agree on overlaps (a compatible family). Requiring total operations to have a unique value on every input, partial operations to have a unique value on their domain, and Laws to hold, we assemble the objects, all morphisms, and their composition. Moreover, we recover the entire space of constrained changes and repairs, including fixed parts and admissible rules. The question of obtaining a desired output from observations here advances to recovering the structure itself.

Following this reconstruction, we investigate when finitely much information suffices. [Chapter 23](../ch23-finite-determination/) treats finite determination via operation graphs, computation from finite tables, and recovery of linear realizations from public values on short operation sequences. For example, in a finite-dimensional linear model over a field with fixed types for inputs, outputs, and finitely many unary operations, if the inputs and operations generate the entire state space and post-operation observations separate states, then the model can be recovered up to unique isomorphism from public values of bounded length depending on the dimension. The chapter gives conditions extending this result over commutative rings together with word-length bounds determined by the rank.

[Chapter 24](../ch24-uniform-finiteness/) moves to total polynomial operations. It decides whether Law residuals vanish after all operation sequences using a finite word length depending only on the number of state variables, the number of operations, the operation degree, and the residual degree—where a residual is the difference between the two sides of an equational Law. When operations are restricted by input conditions, we also examine examples where this uniformity fails.

## Seven-Part Structure and Reading Guide

The definitions and proofs supporting the four questions are arranged in the following order.

| Part | Role |
| --- | --- |
| Part I · Foundations of Laws and Meaning (Ch. 1–3) | Defines what is distinguished and what is preserved via Atoms, Laws, models, and morphisms. Also introduces part-wise descriptions and their assembly. |
| Part II · Families of Realizations and Law Geometry (Ch. 4–6) | Realizes models over commutative coefficient rings and constructs geometry from quantities and Laws. Treats varying families of realizations and their comparison by isomorphisms. |
| Part III · Space of Semantics-Preserving Changes (Ch. 7–9) | Collects all changes satisfying preservation conditions and admissible rules, and studies composition, fixed conditions, and classification. |
| Part IV · Local Changes, Repairs, and Obstructions (Ch. 10–13) | Assembles local data into global objects, and investigates repairs within specified scopes, their obstructions, deformations, and recovery from finite fragments. |
| Part V · Transport, Comparison, and Diagnostics (Ch. 14–16) | Compares structures under changes of readings and coefficients, and links diagnostic information to actual obstructions. |
| Part VI · Observation and Necessary Information (Ch. 17–21) | Proceeds from occurrence identity, definite evaluation of partial presentations, revision, and multi-source integration to observation sufficiency, public completion, integer repair, and observation cost. |
| Part VII · Reconstruction and Finite Determination (Ch. 22–24) | Reconstructs objects and all morphisms from local tables, and advances to finite determination, recovery of linear realizations, and uniform finiteness of polynomial operations. |

Starting with Part I to fix the monograph's meaning of "object," "morphism," and "local" allows all subsequent questions to be read in a single vocabulary. In particular, [Chapter 3](../ch03-contexts-and-local-models/) distinguishes treating declarations piece by piece from reading states and values partially. This distinction is essential for separating assembly from local data and determination from finite information. Gluing along open subsets of coefficient spaces is introduced from Part II onward as a distinct restriction mechanism.

Four connections run through the entire monograph:

- **Semantics and Geometry**: representing models and morphisms geometrically and reading them back.
- **Changes and Obstructions**: analyzing repairability and degrees of freedom from admissible corrections.
- **Repair and Observation**: linking the diagnostics of Part V to the necessary information of Part VI.
- **Local and Global**: linking the assembly theorems of Chapters 3, 10, and 13 to the reconstruction and finite determination of Part VII.

Tracking the same objects and maps—beginning with the ledger example—across multiple chapters makes these connections concrete.

Each chapter proceeds by specifying the required inputs, constructing objects and maps from them, and proving their properties. Global notation is collected in [Common Notation](../notation/), while supporting material on logic, algebra, gluing, and obstructions is gathered in Appendices A–D. [Appendix E](../appendix-e-change-paths-and-costs/) advances to multi-step change paths, treating temporary resource requirements, costs, and the space of optimal paths.

## Relation to Formal Methods and Static Analysis

When applying AAT to software, **the single source of truth about the implementation resides in the source code**. Laws specify what is to be preserved, and what exists in the implementation is read from the code along those Laws. A model representing the current implementation is the mathematical representation of the structure obtained by this reading; each description is linked back to the source code and re-read as the code changes. The difference from formal methods that write and maintain a specification model separately from code lies in this implementation-first starting point. Connections with formal methods that verify code directly can also be established through guarantees on the read properties.

The semantics treated by AAT includes **design roles and preservation conditions that are not determined by syntax, types, or call graphs alone**. Reading two values in a ledger as a balance split and imposing distinct conservation laws on addition and internal transfer is one such example. Such semantics is made explicit via Laws and an Atom vocabulary, and the corresponding structure is extracted through code reading and static analysis. After confirming the scope of that correspondence and its guarantees, we analyze the space of realizations and changes satisfying the conditions, repair obstructions, and necessary observations. Semantics-based static analysis can likewise be used for this extraction and property verification.

**The theory of AAT does not depend on any specific programming language or framework.** What the theory manipulates are states, operations, relations, quantities, and the Laws imposed upon them. While the method of reading code is adapted to each implementation, once the structure described in the common Atom vocabulary and Laws satisfies the hypotheses of a theorem, the same mathematics applies to implementations in different languages or frameworks. Even when the implementation style changes, one can continue to ask in a single common language what a change preserves.
