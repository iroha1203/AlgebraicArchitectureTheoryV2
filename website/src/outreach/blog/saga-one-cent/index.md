---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "SAGA's Cape of Good Hope: The One Cent That Cohomology Caught",
  "title": "SAGA's Cape of Good Hope: The One Cent That Cohomology Caught | iroha1203.dev",
  "description": "A Lean-proved cohomology theorem detects a real sub-cent rounding failure across 42 microservices in train-ticket and verifies a repair before implementation.",
  "dateStr": "2026-07-18",
  "tags": [
    "SAGA",
    "Cohomology",
    "Microservices"
  ],
  "cover": "/assets/outreach/SAGA_Cape_of_Good_Hope.jpg",
  "ogImage": "/assets/outreach/SAGA_Cape_of_Good_Hope.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 154,
  "relatedPapers": [
    "saga"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/saga-cape-of-good-hope"
}
---

## Summary

- This is the sequel to [the SAGA theorem article](../saga-theorem/). Previously, I explained how "locally correct, globally broken" failures are formalized and proved in Lean 4. Here, I report applying that theorem to an external open-source codebase.
- In [train-ticket](https://github.com/FudanSELab/train-ticket)—a microservice research benchmark written with no knowledge of this theory—the exact structure required by the SAGA theorem's hypotheses appeared naturally.
- Three services each obey their own money convention, yet a sub-cent refund remainder vanishes without being booked anywhere. ArchSig returned both verdicts ("locally lawful" and "nonzero loop obstruction") together, and supplying a candidate repair switched the CI gate from blocked to pass.
- The failure itself—a sub-cent rounding drift—is small, but the result confirms that the theorem's hypotheses occur in real code and that the end-to-end measurement pipeline works on external data.

## 0. Background

The goal of this project is to treat software architecture as a mathematical object studied with definitions, theorems, counterexamples, and certificates, rather than only diagrams and heuristics. For readers new to the series, here are the core terms:

| Name | Overview |
| --- | --- |
| **AAT (Algebraic Architecture Theory)** | An algebraic-geometric theory of software architecture. Typed minimal facts read from code (**Atoms**) are constrained by equations (**Laws**), modeling an architecture as the geometry of their solutions |
| **SAGA theorem** | AAT's central comparison theorem establishing that whether local repairs glue into a global repair is computable as the vanishing of cohomology $H^1$. Machine-verified in Lean 4 (named after Serre's GAGA; unrelated to the distributed-transaction Saga pattern) |
| **ArchSig** | A Rust measurement tool built on AAT. Given observation data (ArchMap) and Laws, it computes gluing obstructions deterministically and returns certificate-backed verdicts |
| **Lean** | A theorem prover in which AAT's theorems are machine-checked |

The previous article covered the proof of the SAGA theorem. The next question was whether the structure its hypotheses require actually occurs in real software.

## 1. Do the theorem's hypotheses occur in real code?

The SAGA theorem is proved in Lean 4 with zero `sorry` and only Lean's standard axioms. Its mathematical correctness is established.

What remained to test was whether **the structure described by its hypotheses exists in real software**. A sound theorem whose hypotheses only hold in artificial examples cannot help practical analysis.

In concrete terms, the hypotheses look like this: treat each service as a "chart" and the convention it enforces on itself as its "Law". Every chart obeys its own Law, and values pass between charts. Yet following those handoffs around a closed loop leaves a discrepancy with nowhere to be reconciled. The quantity measuring that surviving loop discrepancy is the cohomology $H^1$ from the previous article.

The synthetic one-cent demo in our repository—a small Rust sample constructed so that a one-cent rounding discrepancy disappears between modules—demonstrates that *this structure produces the obstruction*. It does not show that *this structure arises naturally*. To test that, I measured an external open-source codebase end to end using the standard user workflow.

The title "Cape of Good Hope" reflects that scope: just as rounding the cape confirmed that a sea route existed rather than that the voyage was complete, this experiment confirms that the route from theory to real code exists.

## 2. Experiment design: measuring an external OSS with the standard workflow

The target codebase is [FudanSELab/train-ticket](https://github.com/FudanSELab/train-ticket), a widely used microservice benchmark based on industrial system surveys. It contains over 40 Java microservices covering ordering, payment, refunds, and consignment. The full repository is roughly 500,000 lines including frontend assets; the measured target is the Java implementation itself, about 28.5 kLOC. Crucially, the codebase was written with no awareness of AAT or ArchSig.

The measurement proceeded in two stages:

**Stage 1 (full observation build).** From the Java sources of 42 services plus a shared module, I built an ArchMap (the set of observed Atoms) using the standard workflow: two independent reading passes, full adjudication of every disagreement, and an audit. This yielded 2,118 Atoms across 43 observation units (contexts). All extraction was performed by lightweight-model subagents (Claude Sonnet) at a measured cost of about 4.1 minutes/kLOC (wall clock, including parallelism).

At this stage, the 24 services observed for money handling already showed 8 different conventions coexisting—`double` fields, raw strings passed through, `BigDecimal` parsed at the point of use, and string concatenation. Each works fine in isolation.

**Stage 2 (SAGA diagnostics).** On top of this full build, I extended the Laws to the full SAGA diagnostic stack and ran the pipeline end to end.

## 3. Finding: a sub-cent discrepancy in a three-service triangle

Inspecting the call graph of the full build revealed the following structure:

**Three services—`cancel` (refunds), `inside-payment`, and `order`—form a triangle of actual calls, and their money conventions disagree on all three edges.**

The three conventions appear directly in the source (commit `313886e9`).

First, `order` stores the order price as a raw string:

```java
// ts-order-service: Order.java
private String price;
```

Next, `inside-payment` parses that string into `BigDecimal` for exact decimal balance arithmetic:

```java
// ts-inside-payment-service: InsidePaymentServiceImpl.java
totalExpand = totalExpand.add(new BigDecimal(order.getPrice()));
```

Finally, `cancel` parses the same string into a `double`, multiplies by 0.8, rounds to two decimal places, and formats it back to a string:

```java
// ts-cancel-service: CancelServiceImpl.calculateRefund
double totalPrice = Double.parseDouble(order.getPrice());
double price = totalPrice * 0.8;
DecimalFormat priceFormat = new java.text.DecimalFormat("0.00");
String str = priceFormat.format(price);
```

One value—"order price"—travels through three incompatible conventions: raw string, exact decimal arithmetic, and floating-point multiplication with rounding. Whenever `0.8 × price` does not terminate at two decimal places (for example, `91.33 × 0.8 = 73.064`), the sub-cent rounding remainder appears in no service's ledger.

The decisive structural fact is that **nowhere in the measured Java sources is there code reconciling all three services' amounts together**. Pairwise handoffs exist (`cancel` reads the price from `order`, `cancel` passes the refund to `inside-payment`, `inside-payment` reads the price from `order`), but no shared reconciliation point covers the triangle.

In the terms of the previous article, the three mismatched edges form a closed loop without a filling face reconciling all three services simultaneously. Ordinary implementation choices assembled the exact hypotheses of the SAGA theorem.

## 4. Measurement: running the diagnostic pipeline

ArchSig's SAGA diagnostics stack in order: raw mismatch measurement (Čech) at the base, followed by grounding (does each chart obey its own Law?), descent (does the discrepancy survive the loop?), comparison (is the before/after comparison mathematically valid?), and the CI gate verdict.

Running the pipeline on this triangle produced the following results (monospace tokens are verbatim tool outputs):

| Stage | Result |
| --- | --- |
| Pre-repair measurement (head) | `MEASURED_NONGLUING_RESIDUAL_CLASS` |
| ├ grounding (does each chart obey its Law?) | `measured_zero` — yes |
| ├ descent (does the discrepancy survive the loop?) | `measured_nonzero` — yes |
| └ comparison (validity of before/after comparison) | `established` |
| Gate decision | `BLOCKED_BY_GATE_POLICY` |
| Measurement with candidate repair | `REPAIR_GLUES_WITHIN_SELECTED_COMPLEX` |
| Before/after comparison | `MEASURED_OBSTRUCTION_NO_LONGER_RECORDED_AFTER_CHANGE` |
| Post-repair gate decision | `PASS_WITHIN_GATE_POLICY` |

Reading each step in order:

- **`grounding = measured_zero`**: `cancel`, `inside-payment`, and `order` each follow their own money convention. Neither a human nor an AI reviewing a single service has grounds to reject it as a local violation.
- **`descent = measured_nonzero`**: The discrepancy around the triangle is still nonzero, and no single service can remove it by changing only its own convention. Relabeling one chart shifts mismatches along its adjacent edges while preserving the loop residue. Fixing it requires a structural change, such as explicitly booking the remainder.
- **Gate = `BLOCKED_BY_GATE_POLICY`**: In CI, this stops the PR even when every module's unit tests pass.
- **Repair → gluing restored → `PASS_WITHIN_GATE_POLICY`**: Supplying a hypothetical repair—"unify the three services' shared reading on scale-2 `BigDecimal` and explicitly book the rounding remainder"—zeros the obstruction on the selected complex, reports that the obstruction is no longer recorded, and flips the gate to pass. The repair is verified to glue before implementation.

The sequence designed in the synthetic one-cent demo (nonzero obstruction → blocked → repair → pass) reproduced in the same order on a real codebase.

## 5. What this experiment established

First, the hypotheses of the SAGA theorem are inhabited in real code. The result moved from "proved with synthetic examples only" to "reproduced on an external open-source system."

Second, the faithfulness contract between the theory and the tool held up under real data. ArchSig is designed to report only what the underlying theorems support. On external input, the chain of verdicts (locally lawful → nonzero loop discrepancy → repair glues) fired in the same order and under the same conditions as the Lean theorems. Invalid declarations were also rejected: falsely claiming that the drifting triangle had a reconciling face failed the consistency check as expected.

## 6. Comparison with LLM review and static analysis

### Comparison with LLM review

Showing these three files to an LLM would likely flag the inconsistency—indeed, LLM subagents (Claude Sonnet) extracted the per-service money conventions in this pipeline. The difference lies in what comes after local reading:

- **Computable non-locality**: An LLM can describe an inconsistency, whereas the measurement proves by computation that no per-service convention change can eliminate the loop residue.
- **Separating benign drift from structural obstructions**: In the full build, mismatches appeared on 5 of the 6 observed handoffs, but all mismatches outside the triangle had $H^1 = 0$ (benign drift fixable locally). Only the triangle produced a nonzero class.
- **Reproducibility and certified zero**: LLM outputs vary across runs (our two independent passes agreed mechanically on only 9.4% of raw observations; see Section 8) and cannot certify "no obstruction." The measurement returns the same verdict for the same input, traceable back to source locations.
- **Pre-implementation repair verification**: Both can suggest fixes, but only the measurement can verify before implementation that a candidate repair restores gluing.

The cost profile also differs. Whole-codebase LLM review pays $O(\text{codebase})$ tokens on every review. Building the ArchMap is paid once with a lightweight model; subsequent changes require only diff updates (underwritten by the reproducibility work in Section 8), while the Rust obstruction computation itself is negligible in cost.

The relationship is division of labor rather than competition: LLMs handle local per-file observation, and mathematics handles global gluing across overlaps. The `grounding = measured_zero` result illustrates this directly—each service was valid within its own review boundary, while the obstruction lived on the overlaps.

### Comparison with type systems and static analysis

In this triangle, both the price stored by `order` and the refund returned by `cancel` have type `String`. To a type checker or static analyzer, they are identical. The mismatch was semantic rather than syntactic: "unparsed amount string" versus "already-rounded refund string."

This is why ArchSig takes **Atoms**—typed minimal observed facts abstracted from code—rather than ASTs or types. Atoms represent structural facts (calls, dependencies) and semantic facts (conventions, responsibilities, state, authority) uniformly. Using Atoms also keeps the pipeline language-independent: the Rust one-cent demo and the Java train-ticket codebase ran through the exact same instrument, Law vocabulary, and diagnostic stages.

## 7. What this report does not claim

To keep claims scoped accurately:

- **The instrument did not discover the mismatch unassisted**: Raw mismatches came from the base observation layer and source-backed inputs. The SAGA pipeline's contribution is certifying local lawfulness, certifying that the loop discrepancy is nonzero, pre-verifying the repair, and connecting those verdicts to a CI gate as a single deterministic chain.
- **The repair is not implemented in code**: `PASS_WITHIN_GATE_POLICY` is a pre-verification verdict on a candidate repair, not a patched deployment.
- **Runtime financial impact was not measured**: The code confirms that the rounding remainder is unbooked, but quantifying frequency or monetary total requires runtime measurement, which we did not perform.
- **No criticism of train-ticket is intended**: It is a research benchmark, not a production system; the point is that common coding patterns naturally realize the theorem's hypotheses.

## 8. Next steps: supply engineering

With the route from theory to real code confirmed, three engineering challenges remain:

1. **Observation reproducibility**: When two independent LLM passes read the same code, raw mechanical agreement was 9.4%. However, across 2,819 adjudicated disagreements (full source re-reads by subagents), only 29 items were rejected as incorrect. Factual accuracy reproduced; roughly 90% of divergence came from naming differences, with the rest from granularity and single-pass omissions. Adding naming, granularity, and notation conventions along with normalized matching keys raised key convergence from 0.32 to 0.74 in re-extraction experiments. The target is 0.8; until then, dual passes plus full adjudication ensure quality, after which incremental diff updates become practical.
2. **Supply abstraction**: Satisfying SAGA's supply contract required inspecting ArchSig's evaluator source code, which is not a workflow for end users. SAGA supply needs the same abstraction ArchMap already has—pointing at a target loop and assembling the required observations automatically.
3. **Further measurements**: Runtime measurement to quantify impact (money-weighted analysis), plus a second and third external open-source codebase.

The experiment confirms that "locally correct, globally broken" appears as a measurable $H^1$ obstruction in real open-source code. The next phase is improving observation reproducibility and usability.

## References

- [The SAGA Theorem Article](../saga-theorem/)
- [SAGA Paper Page](../../papers/saga/)
- [SHIGURE Monograph (Mathematical Text)](../../../aat/)
- [ArchSig](../../../archsig/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License; includes the dogfooding record, one-cent demo, and SAGA proof record)
- Target codebase: [FudanSELab/train-ticket](https://github.com/FudanSELab/train-ticket) (commit `313886e9`)
