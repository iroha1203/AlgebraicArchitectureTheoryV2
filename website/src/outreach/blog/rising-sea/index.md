---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "The Rising Sea of Software Engineering — Rebuilding the Discipline on Algebraic Geometry",
  "title": "The Rising Sea of Software Engineering — Rebuilding the Discipline on Algebraic Geometry | iroha1203.dev",
  "description": "Tests pass, production breaks—and that failure has a mathematical name. Why we are rebuilding software engineering on Grothendieck's Rising Sea and Lean 4.",
  "dateStr": "2026-07-07",
  "tags": [
    "AAT",
    "Rising Sea",
    "Algebraic Geometry"
  ],
  "cover": "/assets/outreach/RisingSeaCover.jpg",
  "ogImage": "/assets/outreach/RisingSeaCover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 156,
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/the-rising-sea-of-software-engineering"
}
---

## Summary

- When unit and integration tests pass yet production fails, the underlying failure mode is locally consistent fragments failing to glue globally—a structure formalized in sheaf theory by cohomology, starting with $H^1$.
- **AAT (Algebraic Architecture Theory)** follows Grothendieck's "Rising Sea" method: raising the level of abstraction from language-specific code to **Atoms** and **Laws** so gluing obstructions become computable objects.
- This article separates what is already proved and implemented (the SAGA theorem, ArchSig), what operational workflows this enables, and what remains unproven (the descent theorem, higher obstructions, and observation fidelity).

AI now writes code faster than humans can review it. At the same time, no matter how much teams invest in tests and CI/CD, end-to-end failures continue to occur. Unit tests pass, integration tests pass, CI is green, and production breaks anyway.

This is not primarily a shortage of test coverage or pipeline speed. It is a mismatch in the level of abstraction at which software engineering frames the problem. Below, I separate what has been proved and built, what future workflows this points to, and what remains open.

For first-time readers, here is a summary of the terms used in this article:

| Name | Overview |
| --- | --- |
| **AAT (Algebraic Architecture Theory)** | An algebraic-geometric theory of software architecture, axiomatized on Atoms |
| **Atom** | AAT's axiomatic primitive: an architectural fact abstracted away from specific code, languages, or libraries |
| **Law** | A constraint imposed on Atoms, formulated as an equation |
| **SAGA theorem** | AAT's central comparison theorem: the $H^1$ built from architecture semantics coincides with the Čech cohomology $\check{H}^1$ on the Atom-generated site. Proved in Lean 4 (named in homage to Serre's GAGA) |
| **ArchSig** | A Rust measurement tool grounded in AAT; detects gluing obstructions from observation data (ArchMap) and Laws |
| **SFT (Software Field Theory)** | The dynamical counterpart describing how software evolves over time (AAT is statics; SFT is dynamics) |
| **Lean** | A proof assistant in which the theorems of AAT and SFT are formally verified |

Throughout this article, *proved results*, *design vision*, and *unproven problems* are kept strictly separate.

## 1. End-to-end failures have a mathematical name

Tests and CI verify **local correctness**. A unit test checks one cross-section of a single module; even an integration test checks a finite, chosen set of paths.

End-to-end failures have a different structure: every component is locally valid, yet the integrated system fails. Locally consistent pieces fail to glue globally.

Sheaf theory has exact terminology for this situation: **all local sections exist, while no global section does**. The tool that measures obstructions to gluing is cohomology, beginning with $H^1$.

"All tests green, production broken" has long been called *integration hell* and handled with heuristics. The key point is that the obstruction does not live inside any single component. It lives **on the overlaps between components**—implicit interface assumptions, shared state, and execution ordering. Because none of these belong to a single module, 100% unit test coverage does not remove them. As long as checks remain purely local, overlap inconsistencies stay out of reach in principle.

Traditional software engineering relies on an unstated composition assumption: improve the parts and the whole improves. The gluing problem states that composition is not automatic—local correctness does not sum to global correctness.

## 2. Why AI-driven development amplifies the gap

AI-driven development makes this problem more visible for a straightforward reason. AI is effective at generating locally correct code fragments. As generation speed increases, inconsistencies accumulate faster on the overlaps between modules.

Human code review was never only about checking local syntax or logic. Reviewers were also checking—often implicitly—whether a change still matched the assumptions of other modules. That mental gluing check is what can no longer keep pace with generated code.

In principle, there are two ways to close the gap:

1. Use AI to review AI-generated code.
2. Turn gluing checks into **decidable mathematics**.

The first approach faces an infinite regress: who verifies the reviewer? When generated artifacts judge other generated artifacts, no single agent's verdict carries independent authority. This project takes the second path.

## 3. The Rising Sea — raising the level of abstraction

Grothendieck approached hard problems in algebraic geometry not by attacking them with ad-hoc tools, but by raising the level of abstraction until the problem's structure became transparent. He called this *la mer qui monte*—the rising sea.

Software engineering has largely relied on adding more local tools: write more tests when E2E breaks, speed up CI when integration lags, add contract tests when boundaries fail. Each tool has value, yet the underlying local-versus-global gap persists because the problem is still framed at too low a level of abstraction.

AAT raises that level from code and modules to **Atoms, Laws, sheaves, covers, and gluing**. At that level, "tests pass but production breaks" becomes an ordinary measurable object—a class in $H^1$.

This abstraction also brings practical portability. Because Atoms are abstracted away from concrete syntax, **neither the theory nor the measurement depends on a specific language, framework, or library**. A Rust microservice system and a Java monolith are governed by the same theorems once observed into Atoms. Tooling does not need to be reinvented for every ecosystem, and the theory does not go stale as stacks change.

One difference from Grothendieck's program is verification. The classical foundations in EGA and SGA were written in thousands of pages of prose, requiring major effort to maintain. AAT pairs its mathematical text with **Lean 4**, keeping definitions, theorems, and dependencies machine-checked. The central result is named the **SAGA theorem** in homage to Serre's GAGA comparison theorem between algebraic and analytic geometry, bridging architecture semantics and algebraic geometry with machine verification.

Nor is the Rising Sea abstraction for its own sake. Just as Grothendieck kept concrete problems like the Weil conjectures at the center, AAT keeps a concrete engineering failure—end-to-end gluing breakage—as its target.

## 4. What is already proved and built

The following components are already in place:

- **The AAT mathematical text**: a pure mathematical formulation axiomatized on Atoms, written independently of tooling details.
- **The SAGA theorem**: a comparison theorem identifying the semantic-repair $H^1$ with the Čech cohomology $\check{H}^1$ on the Atom-generated site, proved in Lean 4. Across 352 cycles of an automated proof loop, the first 347 cycles established impossibility boundaries for predicate-only Laws; switching Laws from predicates to equations closed the proof in the final 5 cycles. See [the SAGA theorem article](../saga-theorem/) for details.
- **Lean 4 formalization**: definitions, theorems, and counterexamples formalized without `sorry`, restricted to statements expressible in AAT's vocabulary.
- **ArchSig**: a Rust measurement tool taking observation data (ArchMap), rules (LawPolicy), and an evidence contract as input, with working $H^1$ obstruction detection. Its core design rule is to **report only what follows from the given contract and avoid guessing or filling in missing inputs**.
- **SFT (Software Field Theory)**: the dynamical counterpart to AAT's statics, studying how changes propagate over time, with initial theorems in place.
- **Self-application in development**: this repository itself is developed with AI agents implementing changes, adversarial reviews and Lean gates verifying consistency, and a human setting questions and acceptance criteria—testing the intended workflow on its own codebase.

## 5. Vision 1 — everyday use without exposing the math

From here on, I describe design vision rather than completed results.

The first target workflow is routine development:

> An engineer finishes a change and runs ArchSig. A few obstructions are reported. The engineer updates the code, the obstructions clear, and an end-to-end failure is prevented before deployment.

What matters here is that categories, sheaves, and cohomology stay out of sight. The engineer runs a check, receives an obstruction report, fixes the issue, and moves on—much like running a linter. Requiring engineers to learn algebraic geometry has never been the goal.

There is also a deeper shift. "An end-to-end failure was prevented" is a counterfactual; failures that never happen cannot be observed by runtime tests. Tests prove their value only after a bug exists. Grounding obstructions in theorems allows the statement "without this change, the local pieces would not have glued" to be derived as a logical consequence rather than folklore.

## 6. Vision 2 — a deterministic gate for multi-agent development

A second scenario involves heavier automation:

> Multiple AI agents coordinate to write, test, and revise code. ArchSig sits at the deployment gate; when it reports an obstruction, the agents read the output and adjust the code.

When code, tests, reviews, and fixes are all AI-generated, probabilistic checks alone do not provide a stable reference point. A deterministic gate grounded in formally verified theorems over an explicit contract supplies that reference point.

In this setting, refusing to emit unsupported judgments becomes a safety requirement. A human can interpret a vague warning with context; an agent reads output literally and acts on it. Ambiguous warnings can push automated repair loops into divergence.

In this division of labor, humans shift from writing every line to **defining the rules**: authoring the LawPolicy, choosing the observation vocabulary, and deciding what counts as acceptable. Agents execute implementation, deterministic gates verify compliance, and humans set the constraints.

Economics also favors this split. ArchSig's deterministic computation is negligible in cost compared to LLM inference, and re-checking Lean proofs is similarly cheap. As compute constraints tighten, catching errors early with a deterministic gate is far cheaper than relying on LLMs to review other LLMs.

## 7. What remains unproven

To keep open problems clearly separated from completed results, here is what remains unresolved:

- **The descent theorem (converse direction)**: determining the exact conditions under which local correctness implies global correctness. The detection direction (a global repair exists implies the obstruction vanishes) is well underway, while the converse (a vanishing obstruction implies a global repair exists) remains open.
- **$H^2$ and higher obstructions**: higher-order obstructions and derived extensions are intentionally deferred.
- **Fidelity of the observation layer**: ArchSig's verdicts can be no more accurate than how faithfully ArchMap represents the actual codebase. This is an engineering challenge rather than a mathematical one; the current defense is keeping raw observations separate from subjective judgments.
- **Validation on real codebases**: demonstrating that $H^1$ detection catches real gluing failures that human reviewers missed. Practical value as a tool will be decided here.

Once the descent theorem is proved, ArchSig can check its hypotheses directly: confirming where local tests suffice for global consistency, and pointing to where E2E testing should focus when those hypotheses fail.

## 8. Reporting only what can be decided

Finally, it is worth stating explicitly what ArchSig does **not** claim.

ArchSig decides whether a change is consistent within the declared vocabulary and Laws. It does not claim that a change is "good design." That boundary is intentional.

A tool that makes claims beyond what its inputs support will eventually produce false assurances. A tool that stays within what it can formally decide remains reliable within that scope—which is what a deployment gate requires.

## 9. Closing

The local-to-global gap in software engineering calls for mathematical tools that match the structure of the problem, backed by machine verification.

Significant open problems remain—descent, higher obstructions, observation fidelity, and real-world validation. With the SAGA theorem connecting the axioms to $H^1$, the path to addressing those next questions is now concrete.

## References

- [Rising Sea Paper Page](../../papers/rising-sea/)
- [The SAGA Theorem Article](../saga-theorem/)
- [SAGA Paper Page](../../papers/saga/)
- [SHIGURE Monograph (Mathematical Text)](../../../aat/)
- [ArchSig](../../../archsig/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License)
