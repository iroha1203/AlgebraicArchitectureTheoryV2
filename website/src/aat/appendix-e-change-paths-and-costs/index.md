---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Appendix E: Change Paths, Migration Width, and Costs"
heading: "Appendix E: Change Paths, Migration Width, and Costs"
eyebrow: "Appendix E"
abstract: "Constructs path costs, simultaneous change width, and temporary connection resources from admissible one-step change rules, establishing exact lower bounds and attainment for finite migrations, optimal word graphs on finite state graphs, and recovery of the full optimal path groupoid from time-indexed local data."
description: "Appendix E of the SHIGURE monograph on Algebraic Architecture Theory: admissible paths and reconstruction, Laws vs. migration width and temporary resources, finite state graph optimization, time-indexed local composition of optimal path groupoids, and inter-theory connections."
order: 131
llmsLabel: "AAT Appendix E: Change Paths, Migration Width, and Costs"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md"
---

From the rules for admissible one-step changes, we construct path costs, simultaneous change width, and temporary connection resources. We treat lower bounds and attainment of resources in finite migrations, optimal words on finite state graphs, and the recovery of the optimal path groupoid from local data incorporating time.

## E.1 Admissible Paths and the General Reconstruction Problem

From the one-step changes and connecting isomorphisms of [Chapter 8](../ch08-constrained-changes-and-completions/), we form paths of finite length. Specify the cost of a one-step change by a function $c:\operatorname{Ob}\mathcal E\to[0,\infty]$ that is invariant under comparison isomorphisms, and define the cost of a path $\gamma=(e_1,\ldots,e_n)$ by $c(\gamma)=\sum_i c(e_i)$. A path of length zero has cost zero. Over paths satisfying the intermediate and endpoint evaluation conditions, set

```math
d(a,b)=\inf\{c(\gamma):\gamma:a\rightsquigarrow b\},
```

with the infimum of the empty set taken to be $\infty$. Finite-cost optimization concerns endpoint pairs with $d(a,b)<\infty$. In an example with infinitely many parallel edges of cost $1/n$, the infimum is zero but is not attained.

**Problem E.1 (Local Composition and Recovery of Optimal Paths).**
From primitive admissibility rules, fixed conditions, and costs, characterize the composition of local paths, exact addition of costs, comparison under changes of presentation and coefficients, attainment of optimal paths, and recovery of all optimal paths together with their comparison morphisms. Optimization on finite state graphs is treated in Theorem E.5, and recovery from finite local data incorporating time is treated in Theorem E.6. General infinite candidate sets, length-unbounded reconstruction from local data alone, and universal minimal extensions between arbitrary theories remain problems beyond these finite constructions.

## E.2 Laws, Simultaneous Change Width, and Temporary Resources

Whether Laws are satisfied is decided by specified residuals or obstruction classes. By contrast, how many components may be changed simultaneously and what temporary resources are needed along the way belong to the data of the admissible one-step changes.

**Example E.2 (Cohomology Dimension Is Not a Measure of Law Violation).**
Take a presentation with one vertex, one loop, and no faces, with coefficients in a field $k$ and identity transport. Then
$C^0=k,\ C^1=k,\ C^2=0,\ d^0=0$,
so $H^1=k$. Here we take the carrier to be $(k,+)$ with the loop acting by translation, imposing only the Law that operations commute with this additive group action, and imposing no additional face Laws between paths. The identity operation satisfies this Law, and there is a path of length zero that leaves the realization unchanged. Therefore $\dim H^1>0$ does not signify a Law violation. Likewise, the feasibility criterion in Chapter 11 uses the vanishing of a designated class $[\delta]$, not the dimension of the cohomology group.

**Setting E.3 (Finite Migration with Named Connections).**
Take the vertices of a finite simple undirected graph $G=(V,E)$ as components, with each vertex having a phase $s_v\in\{0,1\}$. On each edge $e=\{u,v\}$, place a named connection $a_e\in\{0,1\}$ that can be activated only when needed. The primitive Law is

```math
a_e=0\ \Longrightarrow\ s_u=s_v.
```

Over $\mathbb F_2$, this finite Law can be written as $(1-a_e)(s_u-s_v)=0$. In what follows, we consider realizations on this finite set.

Represent a state by the pair $(M,A)$ consisting of the set of migrated vertices $M=\{v:s_v=1\}$ and the set of active connections $A=\{e:a_e=1\}$. The initial state is $(\varnothing,\varnothing)$ and the target state is $(V,\varnothing)$. A one-step change migrates a nonempty subset $B\subseteq V\setminus M$ of unmigrated vertices at once while updating the connection set to $A'$ within the same step:

```math
(M,A)\longrightarrow(M\cup B,A').
```

We require the Law to hold at both endpoints, and define the width to be $|B|$ and the resource usage at each state to be $|A|$. Updating connections is a primitive operation included in this one-step change and is not counted toward vertex width. Imposing a rule under which connections can only be updated at separate time steps yields a different path problem.

**Theorem E.4 (Exact Minimum of Migration Width and Connection Resources).**
Fix $w\ge1$. For an ordered partition $V=B_1\sqcup\cdots\sqcup B_\ell$ of the vertex set with $1\le|B_i|\le w$, set
$M_i=B_1\cup\cdots\cup B_i$. Also let
$\partial_GM=\{\{u,v\}\in E:|\{u,v\}\cap M|=1\}$
be the set of edges joining the two phases. The minimum peak temporary resource required by a migration path of width at most $w$ is

```math
b_w(G)=
 \min_{(B_1,\ldots,B_\ell)}
       \max_{0\le i\le\ell}|\partial_GM_i|.
```

For $V=\varnothing$, the value is taken to be zero. For $w=1$, this value minimizes the maximum number of edges crossing each prefix of a vertex ordering, i.e., it is the cutwidth of the graph.

**Proof.**
Reading the primitive Law edge by edge, a state $(M,A)$ satisfies the Law if and only if $\partial_GM\subseteq A$. Along any migration path, each vertex changes phase exactly once, so the migrated subsets at each step form an ordered partition as above. At each state we have
$|A_i|\ge|\partial_GM_i|$,
so the peak of every path is at least the right-hand side.

Conversely, given any ordered partition, update the connections at each step to
$A_i=\partial_GM_i$.
This is an admissible operation in Setting E.3 and satisfies the Law at every state. The connection sets at the start and end are empty, and the peak equals precisely the value for that partition. Since there are finitely many partitions, the minimum is attained. □

If no connections are used at all, a nonempty connected graph has only two Law-satisfying states: all vertices in phase $0$, or all vertices in phase $1$. Consequently, migration is impossible whenever $|V|>w$. This holds even for a path graph: even with locally simple dependencies, a small admissible width without connections obstructs migration. On the other hand, given $V\ne\varnothing$ and a connection budget $b\ge0$, the required width is found exactly as the minimum $w\in\{1,\ldots,|V|\}$ such that $b_w(G)\le b$.

## E.3 Optimization on Finite State Graphs

**Theorem E.5 (Resources, Costs, and All Optimal Words on a Finite Graph).**
Let $S$ be a finite set of states satisfying the Laws and evaluation conditions, and let the admissible primitive one-step changes form the edges of a finite directed multigraph. Assign to each edge a nonnegative rational cost $c(e)$ and a nonnegative integer width $w(e)$, and to each state a nonnegative integer resource $r(s)$. Fix a start state $a$, a target state $b$, and a maximum width, and remove all edges exceeding that width.

If $b$ is reachable from $a$, then the minimum possible peak resource $\rho_*$ along a path is attained. Furthermore, among all paths whose resource stays at most $\rho_*$, the minimum cost $d_*$ is also attained. Both values and one attaining path can be computed in finite time. In addition, from the resource-restricted graph one can construct a finite directed graph that generates all cost-minimal path words.

**Proof.**
Test the finite set of candidate resource values $\{r(s):s\in S\}$ in increasing order. For each threshold $\rho$, perform a finite search for reachability from $a$ to $b$ in the subgraph induced by states with $r(s)\le\rho$. The first threshold for which $b$ is reachable is $\rho_*$, and that search yields an attaining path.

Fix this subgraph henceforth. If a path visits the same vertex twice, deleting the intervening cycle preserves both endpoints and admissibility, and does not increase the cost since edge costs are nonnegative. Hence for reachable endpoints, a simple path with at most $|S|-1$ edges (length zero if $a=b$) attains the minimum cost. Since there are finitely many such paths, $d_*$ can be computed even by enumeration.

To capture all optimal words, one must not discard cycles wholesale, because an optimal path may traverse zero-cost cycles arbitrarily many times. For each vertex $s$, compute the minimum cost $d_a(s)$ from $a$ to $s$ and the minimum cost $d_b(s)$ from $s$ to $b$. Among edges with finite endpoint distances, retain only those satisfying

```math
d_a(s)+c(e)+d_b(t)=d_*,\qquad e:s\to t.
```

Every prefix and suffix of an optimal path must be shortest, since otherwise replacing it by a shorter path would strictly lower the total cost; hence all edges of every optimal path are retained. Conversely, for any retained edge, the triangle inequalities
$d_a(t)\le d_a(s)+c(e)$ and
$d_*\le d_a(t)+d_b(t)$
imply $d_a(t)=d_a(s)+c(e)$. Summing this equality along any $a$-$b$ path in the retained graph gives total cost $d_a(b)-d_a(a)=d_*$. Thus this finite graph generates precisely all optimal words, including those containing zero-cost cycles. □

## E.4 Time-Indexed Local Composition and All Minimal Solutions

Concatenating spatial local paths alone can produce mismatches in timestamps or connecting isomorphisms on overlaps. We therefore include the finite time sequence $0,\ldots,n$ and retain the states, one-step changes between consecutive times, connecting isomorphisms, endpoint identifications, and fixed conditions as primitive variables. We write $n$ for the length to distinguish it from the admissibility rule $H$ of Chapter 8.

Fix an input to the finite-carrier algorithm of Theorem 23.2: specify the types of theories, translations, and records together with admissible type comparisons by a finite groupoid $\mathcal T$, and give finite carriers for each type, finite primitive declarations and Laws, finite parameters and witnesses, and terminating decision procedures for admissibility, comparison, and evaluation conditions. Candidate states and one-step changes are generated by enumerating all operation tables, relation tables, and records on the specified carriers and checking the primitive conditions. Candidate comparisons are generated by enumerating all component bijections together with admissible type comparisons and witness correspondences, and checking the preservation conditions including those for the inverses. By Theorems 22.2, 22.5, and 23.2, this procedure exhausts all states, one-step changes, and all comparison morphisms between them.

In the groupoids $\mathcal M,\mathcal E$ of states and one-step changes and in $\mathrm{Path}_{H,n}$, fix type comparisons to be morphisms of $\mathcal T$. Below we consider the full subgroupoid $\mathcal P^{\mathrm{fin}}_{H,n}$ of $\mathrm{Path}_{H,n}$ consisting of paths that use these specified types, carriers, parameters, and witnesses. The start $a$ and target $b$ are fixed on the specified carriers, and endpoint identifications are kept in the record. Although the objects are restricted to a finite family, all comparison morphisms between those objects are retained. We do not assume that this finite family represents paths with larger carriers or unspecified records.

Let the value set of each variable $v$ be a finite set $X_v$, and represent each Law and naturality equation as a finite relation on the set of variables it reads. For slots where the type also varies, include a finite type tag and check compatibility between the tag and the value. The terminating decision procedures above also become finite relations upon evaluating them over all entries of the finite candidate tables. Let the cost of a one-step change be a sum of nonnegative rational-valued local functions $c_\alpha$ reading its primitive record, each invariant under comparison isomorphisms of local records.

Place bags $\mathsf B_t$ covering the finite set of variables at the vertices $t$ of a finite tree, requiring that the support of every relation and every cost function be contained in some bag, and that for every variable the set of bags containing it be connected. The latter is called the running-intersection condition. Assign each relation and each cost function to exactly one bag containing its support. A single bag containing all variables always satisfies these conditions, while decomposition into smaller bags reduces computational complexity.

**Theorem E.6 (Composition of Local Costs and Optimal Path Groupoid).**
From the finite primitive input above, one can recover the minimum cost in $\mathcal P^{\mathrm{fin}}_{H,n}$ and all objects attaining that value by local minimization and addition of tables. Furthermore, from the finite table of primitive comparison morphisms and their naturality equations, one can recover all comparison morphisms, identities, inverses, and compositions between optimal objects. Hence one recovers the entire full subgroupoid of optimal objects within this finite family. The value for an empty family of paths is taken to be $\infty$.

**Construction and Proof.**
Choose a root for the tree, let $p(t)$ be the parent of each non-root vertex $t$, and let
$\mathsf S_t=\mathsf B_t\cap \mathsf B_{p(t)}$
be the shared variables, with $\mathsf S_t=\varnothing$ at the root. For a bag assignment $x\in\prod_{v\in \mathsf B_t}X_v$, set $C_t(x)=\infty$ if it violates any relation assigned to $t$, and otherwise set $C_t(x)$ to be the sum of the cost functions assigned to $t$. For each assignment $\sigma$ to the shared variables, compute bottom-up from the leaves:

```math
D_t(\sigma)=
 \min_{\substack{x\in\prod_{v\in \mathsf B_t}X_v\\x|_{\mathsf S_t}=\sigma}}
 \left(C_t(x)+\sum_{u:\,p(u)=t}D_u(x|_{\mathsf S_u})\right),
```

where $\min$ and $+$ are the min-plus operations on $[0,\infty]$, with the empty minimum equal to $\infty$.

By the running-intersection condition, any variable appearing in both the subtree rooted at $t$ and the rest of the tree belongs to $\mathsf S_t$, and any variable shared by the subtrees of two distinct children belongs to $\mathsf B_t$. Therefore, matching the shared values in the formula exhausts all gluing conditions between child assignments. Each relation is checked in a single bag containing its support, and each cost is added exactly once. By induction from the leaves, $D_t(\sigma)$ is the minimum cost of an admissible assignment to the entire subtree at $t$ agreeing with $\sigma$. The value at the root is the global minimum cost.

Rather than choosing a single minimizing bag assignment, store all bag assignments attaining each finite minimum. For entries with $D_t(\sigma)=\infty$, there is no admissible assignment and nothing is stored. If the root value is $\infty$, the path groupoid is empty. If the root value is finite, combining the stored assignments top-down by propagating shared values yields all globally optimal assignments. Conversely, if the restriction of a globally optimal assignment to some subtree were not minimal for its shared values, replacing it by a smaller assignment would decrease the global cost. Thus every globally optimal assignment appears in this procedure.

We now make explicit how assignments are converted back into paths. For $n\ge1$, reconstruct from the primitive table of each step the one-step change $e_i$ together with its source and target $s(e_i),t(e_i)$ via Theorems 22.2 and 22.5. For adjacent steps, reconstruct the isomorphism
$\lambda_i:t(e_i)\xrightarrow{\sim}s(e_{i+1})$
chosen from the full comparison table, and at the two endpoints reconstruct $\alpha:s(e_1)\xrightarrow{\sim}a$ and $\beta:t(e_n)\xrightarrow{\sim}b$. Because the sources, targets, and preservation equations are checked by the finite relations, the resulting tuple is an object of the iterated $2$-fiber product of Chapter 8. The intermediate steps, fixed parts, and evaluation conditions likewise check the original conditions. Conversely, reading out the components of any path in $\mathcal P^{\mathrm{fin}}_{H,n}$ lands in the candidate value domains and satisfies the same relations. Applying the round-trip law between reading and assembling primitive tables at each step and each connection recovers the original path and the original assignment, respectively. For $n=0$, the same argument applies to a state $x$ and endpoint identifications $x\cong a, x\cong b$.

Finally, fix two optimal objects. Take all primitive components of comparisons $\gamma_i:e_i\to e'_i$ of the one-step changes as candidate variables. In addition to the preservation equations for operations, translations, and witnesses, impose the connection and endpoint equations

```math
\lambda'_i\,t(\gamma_i)=s(\gamma_{i+1})\,\lambda_i,
\qquad \alpha' s(\gamma_1)=\alpha,
\qquad \beta' t(\gamma_n)=\beta
```

and the fixed-part conditions as finite relations. This is precisely the definition of a morphism in the iterated $2$-fiber product. For $n=0$, impose $\alpha'\gamma=\alpha,\ \beta'\gamma=\beta$ on a state comparison $\gamma:x\to x'$. Form tree bags containing the supports of these variables and relations (a single bag suffices). Running the assembly above with all costs set to zero enumerates all comparison tuples satisfying the conditions. By the enumeration of all component bijections and separation of morphisms in Theorem 23.2, no morphism is missing and no extraneous morphism is produced. Identities, inverses, and composition are given componentwise on the tables of primitive morphisms and preserve the commuting equations above. Thus not merely the isomorphism classes of objects, but the entire groupoid is recovered. By comparison-invariance of cost, optimal objects are closed under isomorphism inside $\mathcal P^{\mathrm{fin}}_{H,n}$. □

This fullness requires not restricting comparisons to a single representative. For example, a $2$-element carrier with no additional structure has two automorphisms—the identity and the swap—so a comparison table containing only the identity does not recover the original groupoid even though it has the same objects. Also, a finite family specified on a named carrier need not contain renamed copies of that carrier as objects. Transport to a renamed carrier is recovery up to isomorphism as treated in Theorem 23.2, which is distinct from claiming that the finite family is isomorphism-closed inside the ambient path groupoid.

For length at most $n$, one simply constructs the finite table for each length $0,\ldots,n$ and compares their minimum values; there is no need to adjoin unpermitted waiting operations artificially. Theorem E.5 treats finite global graphs without bounding length, whereas Theorem E.6 treats time-indexed local inputs for a specified finite family up to all comparisons. Their domains differ, and neither solves the general infinite path family case of Problem E.1.

## E.5 Connections Between Theories and Types of Minimality

By Theorem 2.4, a theory interpretation $u:\mathbb T\to\widetilde{\mathbb T}$ induces a model functor in the opposite direction $u^*:\mathcal A_{\widetilde{\mathbb T}}\to\mathcal A_{\mathbb T}$. Hence a comparison via a common extension theory has the orientation

```math
\mathbb T\xrightarrow{u}\widetilde{\mathbb T}
       \xleftarrow{v}\mathbb T',
 \qquad
 \mathcal A_{\mathbb T}\xleftarrow{u^*}
       \mathcal A_{\widetilde{\mathbb T}}
       \xrightarrow{v^*}\mathcal A_{\mathbb T'}.
```

Lifting endpoints requires additional conditions. For example, take the theory $\mathbb T$ with one sort, two designated constants $c,d$, and no Laws, and form $\widetilde{\mathbb T}$ by adjoining $c=d$. A $2$-element model interpreting $c\ne d$ does not lift to a model of this extension theory. Taking $\mathbb T$ on both sides gives a diagram of the form above, yet yields no path in the extension passing through that endpoint. Moreover, theory interpretations alone do not carry a specification of one-step change costs. Accordingly, the next proposition provides two separate pieces of data: minimality within a specified family of connections, and cost-preserving path comparison.

**Proposition E.7 (Concrete Minimality of Connections and Cost Comparison).**
In Setting E.3, fix a phase set $M$ and order the Law-satisfying connection sets by inclusion. This poset has a unique minimum element, namely $\partial_GM$. Therefore, for a fixed migration ordering of vertices, choosing this minimum element at each step yields the componentwise minimal sequence of connections. Minimizing the peak resource over all orderings separately gives the value of Theorem E.4.

Moreover, if an equivalence of categories is constructed between two path groupoids that is compatible with endpoints and fixed conditions and preserves cost, then their sets of cost values and their infima coincide, and the full subgroupoids of objects attaining the minimum are equivalent. This condition can be constructed from a presentation isomorphism that renames primitive states, one-step changes, connecting isomorphisms, and comparison morphisms bijectively while preserving Laws, composition, endpoints, and each cost function.

**Proof.**
The first assertion follows from the fact that the primitive Law on each edge is equivalent to $\partial_GM\subseteq A$. In the poset category under inclusion, there is a unique morphism from $\partial_GM$ to each admissible $A$, so it is also an initial object in this specified family of connections. Fixing a migration ordering allows the same argument to be applied at each step.

For the second assertion, since the equivalence $F$ preserves costs of objects and costs are invariant under isomorphism, essential surjectivity gives $Fx\cong y$ for any object $y$, yielding the same cost value in the reverse direction as well. Hence the sets of cost values and their infima coincide. When a minimum exists, $F$ and a quasi-inverse restrict to the objects attaining that value, and full faithfulness together with the unit and counit restrict directly, making the optimal subgroupoids equivalent.

In the case of a primitive presentation isomorphism, apply the bijections of names to all components of each finite path and likewise to the components of comparison morphisms. Preservation of Laws and composition yields paths and morphisms, and the inverse bijections yield the inverse functor. Since costs match step by step, their sums also match. This constructs the cost-comparison condition above from primitive inputs. □

Minimality here is minimality within a specified finite family with named connections. Universal minimality of a common extension for arbitrary theories $\mathbb T,\mathbb T'$ requires separately defining morphisms between extensions, preserved observations, interpretations of endpoints, and identifications of comparisons. That general question is included in Problem E.1.

[Monograph Overview](../) · [Notation](../notation/)
