---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "The Goddess of Plenty Smiles at the Summit",
  "title": "The Goddess of Plenty Smiles at the Summit | iroha1203.dev",
  "description": "An AI agent loop proved 16 theorems and refuted 2 in Lean 4 in five weeks—and why tests and code metrics alone cannot certify architectural change.",
  "dateStr": "2026-09-06",
  "tags": [
    "Lean 4",
    "AAT",
    "AI Loop"
  ],
  "cover": "/assets/outreach/annapurna_cover_1600x840.jpg",
  "ogImage": "/assets/outreach/annapurna_cover_1600x840.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 142,
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/the-goddess-of-plenty-smiles-at-the-summit"
}
---

## Summary

- Two candidate changes can pass every test and yield identical metrics and observations, while one preserves global architectural coherence and the other breaks it. We proved in Lean 4 that such pairs exist and that no post-processing of the same observed values can recover the distinction.
- Over five weeks starting August 2, 2026, an AI agent proof loop—guided by human goal-setting, review, and rulings—**proved 16 theorems and refuted 2 claims** (791 Lean 4 files, ~300,000 lines, ~24 billion tokens).
- The original target of unconditional base-change completeness turned out to be false as stated. Analyzing the refutations instead revealed an unremovable idempotent normalization factor $E$ invisible to observation, along with an exact group/torsor/coset classification of compatible changes.
- This article summarizes the mathematical results, how accumulated refutations reshaped the plan, how evidence audits worked in practice, and the three conjectures that follow.

## 1. AAT (Algebraic Architecture Theory) and the question

**AAT (Algebraic Architecture Theory)** analyzes software architecture using algebraic geometry. Starting from source-code observation, implementations are abstracted into typed facts called **Atoms**, and specifications are written as families of equations called **Laws**. Design coherence then becomes a mathematical question: do locally valid pieces glue into a consistent whole?

As a concrete example from earlier posts, consider a one-cent drift in a commerce system. Checkout, payment, and ledger each adopt a locally reasonable rounding rule, yet the customer's card is charged one cent more than the screen displays. Each module satisfies its own rules, while the system as a whole fails. Here, each module's implementation facts are Atoms, an equation such as "displayed amount equals charged amount" is a Law, the aggregated global mismatch is a cohomology class, and reading it off is diagnosis. Earlier work—the [SAGA theorem](../saga-theorem/) and the [Atlas theorem](../atlas-theorem/)—established this measurement framework.

Three terms appear throughout this article:

- **View**: the result of inspecting a codebase at a specific resolution and angle (for instance, service granularity versus module granularity).
- **Transport**: carrying an analysis result from one view to another.
- **Base change**: replacing the underlying base on which the analysis stands (for example, introducing settlement as a new context in the one-cent example). When an operation survives such a swap, we say it is closed under base change.

Every theorem reported here is machine-checked in Lean 4. The question driving these five weeks was: when we change the viewpoint or the underlying base, how much of our analysis and comparisons survives the move?

## 2. Five takeaways for software design

**1. Observation alone cannot always distinguish a sound change from a breaking one.**

There exist two candidate changes with identical test results, metrics, and AAT observations where one preserves global coherence and the other breaks it. No aggregation or post-processing of those observed values can separate the two (Section 5). The distinguishing information lives not in the numbers, but in the structural correspondence connecting the system before and after the change.

**2. The degrees of freedom in a compatible fix are known exactly.**

When one side of an interface changes, the theorem describes the entire space of compatible companion changes on the other side (Section 5). Finding one valid fix determines all others without omission, shifting review from "is this fix valid?" to "how much freedom exists, and which choices are equivalent?"

**3. Normalization invisible to observation remains part of the design.**

Formatting or normalization steps that appear to leave observable behavior unchanged cannot always be merged into one globally consistent operation across a system (Section 4). Fixing an equivalence convention is not the end of design; determining which operations remain sound under that convention is itself part of the architecture.

**4. Necessary and sufficient conditions for divide-and-conquer verification are settled.**

We proved necessary-and-sufficient conditions for combining module-level analyses into a sound conclusion about the whole (Section 3), together with presentation independence showing that results do not depend on how code is split or ordered. Together, they specify when re-checking only a changed region and its overlaps is valid—directly relevant to large codebases and parallel AI development.

**5. Meaning changes cannot pass through the label layer.**

On a fixed base, relabeling alone—changing types, tags, or metadata—cannot alter observable meaning. Meaning-changing edits belong on the horizontal side where the base itself moves (Section 8), giving a structural explanation for why metadata edits preserve meaning.

## 3. Three layers of theorems

The sixteen theorems answer three structural questions:

1. **Can analysis results be transported across views of different resolution and level?**
   Yes, and independently of the route taken. Moving between service-level and module-level analyses, or across abstraction levels, preserves results—so a one-cent drift detected at either granularity matches up as the same inconsistency.
2. **When the base changes, which operations remain valid?**
   We established a direction-by-direction table of conditions: classifying base-indexed operations, base change along refinements, and lifting partial results to higher levels. Not every direction holds unconditionally; the exact boundary of where each holds is the core result.
3. **When can a global conclusion be drawn from finitely many parts?**
   Necessary-and-sufficient conditions are settled for lifting local analyses to the whole and for how far diagnosis survives transport. Conversely, an arbitrary choice of covering can alter the diagnosis of the same system (Section 7), showing why explicit conditions are unavoidable.

## 4. The unremovable normalization factor $E$

The most unexpected finding was an invisible factor sitting inside generated comparisons.

AAT generates comparison morphisms between two views (such as before and after a change, or fine and coarse views). Ideally a comparison is invertible so the two views carry the same information.

A comparison consists of a family of maps, one per object. For the concrete comparison $\beta$ generated from actual inputs, each component provably factors as

$$
\beta = E \circ \alpha
$$

applying $\alpha$ first and $E$ second. Here $\alpha$ is the ideal comparison prescribed by the theory and is provably invertible. The deviation $E$ has three properties simultaneously:

1. **Idempotent**:
   $$
   E \circ E = E
   $$
   Applying $E$ twice yields the same result as applying it once, much like running a code formatter twice.
2. **Invisible to observation**: $E$ changes no observable quantity considered here; under observation it is indistinguishable from the identity map.
3. **Not invertible**: wherever $E$ acts nontrivially, it cannot be undone, so $\beta$ as a whole is not invertible.

The failure of invertibility splits into three distinct regimes: on the raw space $\beta$ is not invertible; restricted to the image of $E$ (the values remaining after normalization), invertibility recovers; and on observable quantities, $\beta$ and $\alpha$ agree exactly. Recovery on the image directly motivates Conjecture A in Section 11.

Could $E$ simply be bundled into one natural operation across all objects and factored out uniformly? We proved that this is impossible. A concrete counterexample shows that normalizing at object $A$ and moving to $B$ disagrees with moving to $B$ first and normalizing there. Because $E$ fails naturality, it remains usable locally at each object yet cannot be removed globally.

## 5. Degrees of freedom and the limits of observation

The strongest theorem classifies compatible changes across an interface.

Consider two sides linked by a comparison, with a reversible change applied to each side. A pair of changes is compatible with the comparison when changing the source side and then comparing matches comparing first and then changing the target side. The theorem establishes four facts at once:

1. **Group and torsor structure**: compatible pairs of changes form a group (closed under composition and inverses, with an identity). Once a single compatible companion change is found, all others are expressed as differences from it, with no privileged origin—a torsor structure.
2. **Coset description**: for comparisons actually generated by the system, source-side changes can always be transported, and the compatible options on the other side form a coset—one solution multiplied by a subgroup characterized by concrete conditions on the input data.
3. **Presentation independence**: rewriting the same design with different file splits or definition orders yields the same classification, proving that the analysis measures semantic structure rather than formatting habits.
4. **Unobservability**: in a fixed concrete example, compare two options:

| In the fixed example | Option A | Option B |
| --- | --- | --- |
| Change on the source side | the same change | the same change |
| Response on the target side | required companion change | nothing |
| Result under the observations considered here | same as B | same as A |
| Compatibility with the comparison | preserved | broken |

The required companion change is uniquely determined, yet observations alone cannot tell Option A from Option B—and no post-processing of those observations can recover the difference.

## 6. The five-stage plan and eighteen research cards

The remainder of this article records how those results emerged over five weeks.

Early theory notes described AAT's architecture as "Grothendieck-like," since much of its local-to-global machinery draws from Grothendieck's algebraic geometry. To replace metaphor with theorems, we laid out a five-stage plan:

- **Stage 0 (Metaphor)**: informal description only
- **Stage 1 (Formalization)**: claims stated mathematically
- **Stage 2 (Constructed instance)**: a concrete object satisfying the claims
- **Stage 3 (Pseudofunctorial coherence)**: transport between views agrees along any route
- **Stage 4 (Base-change completeness)**: all operations close, including base swaps

Stages 0 and 1 were already completed in the theory notes. To establish Stages 2 through 4 in Lean 4, we issued eighteen research cards starting August 2—each fixing a theorem statement, scope, and completion criteria.

## 7. Progress from Stage 2 to Stage 4

On August 2, constructing Atom transport reached Stage 2. The Atlas theorem closed on August 8, and route-independent cross-level transport reached Stage 3 on August 18—four stages completed in under three weeks.

Along the way, the first refutation landed on August 11: the plausible claim that changing the structural covering leaves diagnosis unchanged proved false. Its counterexample clarified where gluing residuals can and cannot appear, feeding directly into counterexample designs for later cards.

Stage 4 proved substantially harder. Its foundation required constructing a fiber product of bases (forming a new base from pairs agreeing over a common base). That foundation theorem closed on August 25 after 111 cycles (each cycle representing one proof step with logged evidence and audit checks), compared to a few to a few dozen cycles for earlier cards.

From that foundation, Stage 4 clearly required decomposition rather than a single monolithic theorem. We split it into six single-responsibility cards and proved all six between August 26 and September 4, with one card requiring 84 cycles and nine spec revisions. The appendix lists all eighteen cards.

## 8. Why Stage 4 did not hold as stated

All six cards closed by proof, yet Stage 4 as originally defined—swapping the base, analyzing there, and carrying results back with every step closed as a theorem—proved false. The proved theorems themselves established that the original target does not hold. On September 4, we decided not to record Stage 4 as achieved.

The obstruction reduced to two facts:

1. **Vertical rigidity**: swapping only extra labels on a fixed base (the vertical direction) cannot support meaning-moving transformations; those belong in the horizontal direction where the base changes.
2. **Non-invertible generated comparisons**: because the unobservable normalization factor $E$ sits inside generated comparisons (Section 4), raw comparisons are not invertible.

## 9. How refutations reshaped the plan

The turning point arrived right after the 84-cycle, nine-revision lift to the upper level. Each revision had left refutation theorems in Lean stating what failed to hold. Reviewing them together revealed three aligned patterns:

- Meaning-moving transformations failed in the vertical direction on two independent cards and succeeded once moved horizontally.
- Lossy identifications broke injectivity and therefore could never serve as components of an invertible comparison.
- Fixing all route data while swapping only the comparison component flipped glueability without changing any observable value.

None of these refutations had been engineered to demonstrate a single phenomenon; they were independent pushbacks from the formal structure pointing to the same underlying factor $E$. We therefore redesigned the sixth card—originally intended to close Stage 4—to identify that hidden structure, settling it by proof on September 4.

The September 5 refutation (showing $E$ cannot be bundled naturally) then shifted $E$ from something to eliminate into something to classify, leading directly to the September 6 theorem on compatible changes and observational limits (Section 5). Individual refutations corrected individual cards, and their accumulation rewrote the plan itself.

## 10. Post-proof evidence audits

Declaring a proof complete and trusting that declaration are separate problems. In our workflow, the agent advances cycle by cycle against a pinned card, logging evidence and audits at every step. Settlement requires, in order: a full completion report, four independent reviews of the same target (two mathematical, two Lean), and a provenance cross-check of the evidence records.

Over the five weeks, those checks stopped execution at the right moments:

- Two cards halted during initial type formalization when defects in the claims surfaced, resuming only after I revised the cards.
- One card halted at the evidence provenance check.
- Two cards were rolled back after "proof complete" was declared when audits caught defects in the evidence records (not in the theorems themselves), requiring completion to be redone.

Across the five weeks, the Lean codebase grew by 791 files and ~300,000 lines, using roughly 24 billion tokens. Maintaining strict stop-on-doubt audits throughout that volume is what allowed speed without eroding trust.

## 11. Three conjectures ahead

The settled results point to three concrete conjectures, none yet proved, each with its next mathematical construction in view:

- **Conjecture A (making normal forms first-class)**: since invertibility recovers on the image of $E$ (Section 4), promoting that image to a first-class object (a Karoubi envelope) should turn the founding claim—that AAT's conclusions factor through the Atom layer—into a Morita equivalence showing both worlds yield essentially the same analysis.
- **Conjecture B (an invariant finer than cohomology)**: base change can preserve the obstruction's cohomology class while changing glueability. Defining a finer invariant should capture that difference, with the torsor classification in Section 5 providing constructive evidence that such a quantity exists.
- **Conjecture C (topological formulation of finite coverings)**: the finite local-to-global condition in Section 3 resembles compactness in topology; translating the covering classification into topological terms is the next step.

Beyond these three conjectures stands the program's central goal: representing the space of architectural meanings as a scheme—a geometric space glued from solution sets of equations. The results from these five weeks map out what transports, which changes preserve comparisons, and what observation cannot see.

## 12. Why "Annapurna"

We named this family of theorems Annapurna.

On June 3, 1950, a French expedition led by Maurice Herzog made the first ascent of an 8,000-meter peak on Annapurna in the Himalayas. Their original objective had been neighboring Dhaulagiri; after reconnaissance under inaccurate maps showed no viable route, they switched targets to match the actual terrain. In Sanskrit, *Annapurna* means "filled with food"—the goddess of plenty.

Our five weeks followed a similar arc: the originally planned target did not exist as defined, and adapting to what the refutations revealed produced a richer classification instead.

---

## Appendix: full five-week record

| Date | Settled result | Verdict | Cycles |
| --- | --- | --- | --- |
| 8/2 | Constructed instance of Atom transport (Stage 2 reached) | Proved | 16 |
| 8/2–8 | Locating where obstructions appear | Proved | 5 |
| 8/2–8 | Constructibility of finite canonical resolutions | Proved | 6 |
| 8/8 | Atlas theorem (resolution invariance) | Proved | 31 |
| 8/11 | Structural covering invariance | **Refuted** | 7 |
| 8/11 | Characterizing where uniform invariance fails | Proved | 27 |
| 8/15 | Transport coherence | Proved | 5 |
| 8/16 | Transport of geometric views | Proved | 7 |
| 8/18 | Cross-level transport (Stage 3 reached) | Proved | 22 |
| 8/25 | Foundation: fiber product of bases and base change | Proved | 111 |
| 8/26 | Classifying base-indexed operations | Proved | 20 |
| 8/27 | Conditions for lifting from finitely many parts | Proved | 8 |
| 8/28 | Conditions for diagnosis to survive transport | Proved | 28 |
| 8/29 | Base change along refinements | Proved | 4 |
| 9/1 | Lift to the upper level | Proved | 84 |
| 9/4 | Gluing of disconnected configurations (redesigned 6th card) | Proved | 21 |
| 9/5 | Can normalization be bundled into one natural operation? | **Refuted** | 4 |
| 9/6 | Transport of comparisons and information lost by observation (final theorem) | Proved | 30 |

*Cycles* denotes the number of loop iterations to completion.

## References

- [Atlas Theorem: How Far Can You Zoom Out?](../atlas-theorem/)
- [The SAGA Theorem](../saga-theorem/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
