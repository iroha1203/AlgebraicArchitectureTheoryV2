---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "AI Reads Your Codebase. Then It Forgets Everything.",
  "title": "AI Reads Your Codebase. Then It Forgets Everything. | iroha1203.dev",
  "description": "Why session-bound AI understanding evaporates after every chat, and how AAT acts as a persistent semantic layer linking code observations, Laws, and algebraic geometry.",
  "dateStr": "2026-09-07",
  "tags": [
    "AAT",
    "AI Coding",
    "ArchMap"
  ],
  "cover": "/assets/outreach/aat_semantic_layer_cover_paper_refined_1600x840.jpg",
  "ogImage": "/assets/outreach/aat_semantic_layer_cover_paper_refined_1600x840.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 140,
  "subtitle": "AAT: A Semantic Layer for the AI Era",
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/ai-reads-your-codebase-then-it-forgets-everything"
}
---

## Summary

- When an AI agent is asked to modify a 200,000-line codebase, it spends substantial tokens searching and reconstructing dependencies and assumptions—only to repeat much of that investigation in the next session unless the resulting understanding is stored in a reusable form.
- This article presents a vision for a persistent **semantic layer** shared by people and AI, storing components, relationships, contexts, and **Laws** with source references, grounded in **AAT (Algebraic Architecture Theory)**.
- Three machine-checked results—the **Atlas Theorem** (resolution changes that preserve diagnostics), the **SAGA Theorem** (correspondence between semantic repairs and geometric obstructions), and **Annapurna** (classification of comparison-preserving changes and limits of observation)—map directly onto reading scope, consistency diagnosis, and change comparison.
- The article distinguishes these proved theorems from open research goals (representability) and tooling still under active development (**ArchMap**, **ArchView**, and **ArchSig**).

## 1. Keeping what AI learns from reading code

“Move email delivery to a shared asynchronous queue.”

The request takes one sentence, but the understanding required to evaluate it is spread across more than 200,000 lines of code. Locating the sending function is straightforward; tracing its callers reveals that two-factor authentication codes and marketing newsletters share the same implementation. One depends on expiration timing, the other on unsubscribe rules. Queue latency and retry behavior directly affect the validity of both features.

Because the entire codebase does not fit into context at once, an AI agent alternates between searching and reading—cross-checking authentication flows, delivery configuration, tests, and design notes to reconstruct assumptions. Unless those relationships and rationales are saved in a reusable structure, the next session repeats the same investigation from scratch.

The goal of this work is to persist architectural understanding as a **semantic layer** shared by humans and AI. Taking ontologies as a starting point for making concepts and relationships explicit, it adds contextual meaning, consistency checking, and change analysis, built on the mathematical foundation of **AAT (Algebraic Architecture Theory)**.

## 2. The same function carries different meanings in context

Consider a single function:

```typescript
sendEmail(to, subject, body)
```

In isolation it simply delivers a subject and body to a recipient. Its architectural meaning comes from its callers and the constraints each use imposes:

| Use | Role in context | Requirements in this example |
| --- | --- | --- |
| Two-factor authentication | Delivers a code required to finish sign-in | Delivery before expiration; explicit rules on which code stays valid after resend |
| Newsletter | Delivers updates to subscribers | Consent verification; honoring unsubscribe requests during delivery |

Placing authentication emails into the same queue as a bulk campaign can delay delivery behind thousands of messages: the send succeeds while sign-in fails because the code expired. For newsletters, a user may unsubscribe after a message is queued, so the system must distinguish consent at selection time from consent at send time and specify which governs delivery.

Evaluating the change requires more than a label on each use; it requires the chain from authentication request through code generation, delivery, and verification, and the exact point where subscription status is checked.

In this article, a **semantic layer** is a layer that stores components, relationships, contexts, and the **Laws** they must satisfy, linked to their source references. An AI agent queries this layer for task-relevant structure and follows references back to source code where implementation details are needed.

## 3. AAT: A geometry of architectural meaning

AAT is developed as pure mathematics starting from **Atoms** and **Laws**. An Atom is a basic unit of architectural fact; a Law is an equation imposed over a family of Atoms. Applied to code, observed facts are recorded as Atoms with context and source references (for example, that authentication requests code delivery or that delivery uses a queue), and properties to verify are expressed as Laws.

AAT views software architecture as a **system of simultaneous equations**. The Laws within each component and the conditions linking components must hold together, and a solution corresponds to a consistent configuration.

The solution set of a system of equations forms a geometric space. Algebraic geometry studies such spaces: whether a valid configuration exists, whether locally valid configurations can be assembled into a coherent whole, and what deformations remain possible when conditions change. Authentication, delivery, and subscription management may each satisfy their local rules, yet working together requires agreement on shared boundaries—such as which authentication code is delivered and when. Assembling local configurations into a global one from agreement on overlaps is called **gluing**; failures of global consistency appear as obstructions to gluing, and architectural changes appear as deformations.

I call this program **Semantic Geometry of Architecture**. Connecting implementation observations to these mathematical objects allows moving from "what is in the code?" to "what is consistent?" and "how can it change?"

## 4. The Atlas Theorem: Choosing reading resolution without losing diagnostics

Across 200,000 lines of code, an agent must choose both scope and detail. Assessing asynchronous email delivery requires expiration and retry rules, not styling details in HTML templates—yet dropping the code that embeds the authentication token would discard essential information. What can be safely omitted depends on which Laws are being checked.

AAT first groups elements that the selected Laws cannot distinguish, constructing a canonical reading that preserves Law evaluations. The [Atlas Theorem](../atlas-theorem/) then establishes when global diagnostics survive that reduction:

> **Atlas Theorem (proved):** When both finer and coarser readings retain enough information for the selected Laws and their comparison satisfies the specified conditions, their diagnostic classes in first cohomology $H^1$ correspond one to one.

First cohomology $H^1$ captures global discrepancies that cannot be removed by local adjustments. A one-to-one correspondence means that, under the theorem's conditions (including proper alignment of parts, overlaps, and overlap data), reading more coarsely neither drops real diagnostics nor introduces spurious ones.

Once a model extracted from code satisfies these conditions, an AI agent has mathematical justification for reading at a coarser resolution for a given property, dropping down to fine detail only when checking another property or editing code.

## 5. The SAGA Theorem: Connecting semantic repairs to geometric computation

Once the relevant scope is selected, the next question is whether its requirements can hold simultaneously. If an authentication code expires in five minutes while the shared queue can take ten minutes, both services obey their local rules yet sign-in fails.

There are two ways to analyze this failure: from the semantic side (which local repairs are allowed and whether they combine into a global fix) and from the geometric side (expressing the Laws as equations and computing their obstruction algebra). Because the two constructions start from different primitives, their agreement requires proof—provided by the [SAGA Theorem](../saga-theorem/):

> **SAGA Theorem (proved):** Choose finitely many parts covering the subject of analysis. When their local data satisfy the required correspondence and consistency conditions, the cohomology $H^1$ built from semantic repairs is isomorphic to the cohomology $H^1$ built from Law equations and obstruction algebra, and their obstruction classes correspond.

This isomorphism turns a semantic question—"what stops local repairs from fitting together globally?"—into algebraic and geometric computation. For models meeting the theorem's conditions, computed obstructions correspond directly to semantic obstructions, giving people and AI verifiable grounds when evaluating fixes.

## 6. Annapurna: Comparing structure through change and the limits of observation

Moving to asynchronous delivery may involve separating the authentication queue, invalidating previous codes on resend, or checking subscription status immediately before send. Identical "delivery succeeded" logs before and after the change do not prove that authentication or subscription requirements survived.

The research series called [Annapurna](../annapurna-summit/) studied how comparisons carry across changes in viewpoint and structure:

> **Annapurna results (proved):** Within the specified structures, we can classify which changes to two compared objects preserve their comparison, and this classification is independent of input presentation. Conversely, there exist pairs of changes that yield identical observations under specified coefficients while differing in compatibility with the comparison, and no post-processing of those observed values can recover the distinction.

The delivery log illustrates this gap: judging a change requires recording structural correspondences across the change, not just outcome metrics. Recording those correspondences and carried-over Laws in the semantic layer provides a mathematical basis for asking which companion changes—such as adjusting code issuance and resend rules alongside delivery—preserve the relationship.

## 7. Research goal ahead: Representing realizations of meaning

The three theorems above address specific pieces of semantic geometry. Beyond them stands an open research goal: a **major theorem representing realizations of meaning as a geometric object**.

A *realization of meaning* is a consistent configuration satisfying both local conditions and overlap agreements for the chosen Atoms and Laws. The goal is to define these realizations independently and prove **representability**—that they correspond naturally to maps into a geometric object. Combined with finite-input algorithms, this would map everyday engineering questions directly onto geometric ones:

| Engineering question | Geometric question |
| --- | --- |
| What does this refactoring preserve? | Is there a correspondence preserving the selected semantic structure? |
| What else must change when delivery becomes asynchronous? | Which deformations remain possible while the conditions hold? |
| Why do local fixes still fail to make the system consistent? | What obstructs gluing? |
| Can the issue be resolved under these constraints? | Does a valid realization exist? |

## 8. Planned workflow with ArchMap, ArchView, and ArchSig

Tooling is being built in three parts: **ArchMap** to record observed structure, **ArchView** to visualize it, and **ArchSig** to analyze it under Laws declared via **LawPolicy**. Returning to the 200,000-line email migration request, the intended workflow runs as follows:

![Proposed workflow: source observations feed ArchMap; ArchMap and LawPolicy feed ArchSig; people and AI use the shared structure, analysis, and source references.](../../../assets/outreach/aat_semantic_layer_workflow_paper_en.png)

1. **Query context (ArchMap):** The AI queries ArchMap for all contexts using email delivery, retrieving authentication and newsletter flows, their requirements, shared data, and source references.
2. **Inspect structure (ArchView):** A human inspects the same structure in ArchView, tracing code issuance through delivery and verification and checking why the AI selected specific edit targets. Future work aims to tie visual detail levels directly to mathematical reading resolutions.
3. **Analyze and compare (ArchSig):** ArchSig evaluates the selected scope under the chosen Laws, with planned extensions to verify resolution-comparison conditions and pre/post-change correspondences.
4. **Edit and update:** Guided by source references, the AI reads only the needed implementation files (code issuance, queue submission, resend handling), applies the change, updates the affected observations, and re-runs diagnosis and comparison.

The semantic structure behind the decision persists for human review and for the next AI session.

## 9. Closing and remaining work

The SAGA Theorem, Atlas Theorem, and Annapurna establish machine-checked Lean 4 foundations for semantic-geometric comparison, diagnostic-preserving resolution changes, and structural change comparison. Substantial tooling work remains: reliable extraction and incremental updates, practical query interfaces, and empirical evaluation in real codebases measuring not only token usage but requirement retention across sessions.

Developers using these tools should not need to learn algebraic geometry. Humans and AI state what they want to build and what must be preserved; the theory and tools connect those questions to semantic structure, compute the consequences, and return evidence grounded in source code.

## References

- [The SAGA Theorem](../saga-theorem/)
- [Atlas Theorem: How Far Can You Zoom Out?](../atlas-theorem/)
- [The Goddess of Plenty Smiles at the Summit](../annapurna-summit/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
