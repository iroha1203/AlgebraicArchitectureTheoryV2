---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Beyond \"Read or Don't Read\": Making Pull Requests Computable with the Rising Sea",
  "title": "Beyond \"Read or Don't Read\": Making Pull Requests Computable with the Rising Sea | iroha1203.dev",
  "description": "How AAT connects static analysis, LLMs, tests, and formal methods into one workflow that makes pull requests computable and guides safe software evolution.",
  "dateStr": "2026-11-19",
  "tags": [
    "AAT",
    "Pull Requests",
    "ArchSig"
  ],
  "cover": "/assets/outreach/software_engineering_rising_sea_cover.jpg",
  "ogImage": "/assets/outreach/software_engineering_rising_sea_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 130,
  "subtitle": "A research vision for connecting static analysis, LLM semantic reading, tests, and TLA+ on a single mathematical foundation.",
  "relatedPapers": [
    "rising-sea",
    "shigure"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/making-pull-requests-computable-with-the-rising-sea"
}
---

As AI writes more production code, engineering teams keep running into the same debate: should humans still read every line AI generates, or stop reading it altogether?

The case for reading is straightforward: without reading the code, it is hard to take responsibility for it or prevent quality from eroding. The case against it is also practical: AI already writes code faster than humans can review it, and line-by-line review no longer scales.

Neither option works well at scale.

- **Read everything**: reviews bottleneck as output grows, negating the speed advantage of AI.
- **Stop reading (rely on tests and AI review)**: tests only cover the paths you wrote, and AI reviewers share correlated blind spots. You ship without knowing what is actually guaranteed and what remains unchecked.

Rather than choosing between those two extremes, we need a middle path.

This article outlines a research vision for building that middle path—**a Rising Sea for software engineering**. The goal is to place **Algebraic Architecture Theory (AAT)** underneath existing tools—static analysis, LLM semantic reading, tests, and formal methods such as TLA+—so they share one geometry and make pull requests computable.

The mathematical foundations of AAT are published in [*Foundations of Algebraic Architecture Theory (Rising Sea)*](https://arxiv.org/abs/2609.27638), alongside ongoing development of the computational tool ArchSig. Here, I describe the broader architecture built on top of that foundation: connecting multiple tools and development stages through a single shared geometry.

## Separating what you do not need to read from the one point that matters

The middle path is not skimming diffs and hoping nothing breaks. It means establishing explicit boundaries over the code you did not read, so you know what is guaranteed and what remains undecided.

Concretely, every code change should partition into three regions:

1. **Verified safe**: parts shown by computation to satisfy the declared rules.
2. **Not yet decidable**: parts where available information is insufficient, and where the tool explicitly reports uncertainty instead of guessing.
3. **Delegated to specialized tools**: concerns such as concurrency or timing races, handed off to dedicated methods like TLA+.

With those boundaries explicit, human review narrows to four responsibilities:

1. Defining the promises and goals that must hold.
2. Resolving the few ambiguities in interpretation that actually change the verdict.
3. Deciding which constraints to relax when no solution satisfies every rule at once.
4. Choosing which design to adopt from the valid candidates that remain.

## Why existing tools alone cannot provide that middle path

Software engineering already has capable tools: type checkers, static analyzers, linters, tests, LLM code readers, and formal methods such as TLA+.

We remain stuck in the read-or-don't-read binary because the evidence these tools produce is heterogeneous and does not compose automatically.

- Type checkers and static analyzers provide sound facts about syntax, types, dependencies, and side effects, but they cannot capture business semantics or implicit requirements.
- Tests verify concrete behavior on chosen inputs and states, but they do not cover unexecuted paths.
- LLMs can extract intent and domain semantics broadly from context, but their outputs fluctuate and cannot stand as guarantees on their own.
- Formal methods like TLA+ verify concurrency properties rigorously, but building an accurate model from real code is difficult, and keeping that model aligned with the implementation is a separate problem.

Because each tool uses its own vocabulary and level of assurance, combining their outputs—deciding whether a change preserves requirements and where a human should look—still happens in the reviewer's head while reading code. Adding another standalone checker does not remove that integration burden. What is needed is a shared geometry underneath existing tools and workflows.

## AAT as a shared foundation

Mathematician Alexander Grothendieck described an approach he called the **Rising Sea** (*la mer qui monte*): instead of attacking a hard problem head-on with ad hoc force, raise the level of abstraction until the structure of the problem makes the solution natural.

AAT applies this approach to software engineering. Rather than accumulating isolated checks per language, framework, or verification method, AAT places one shared geometry beneath them so different engineering questions become calculations in the same setting. Four properties make this practical.

### 1. A minimal starting point: Atoms and Laws

AAT starts from two primitives: **Atoms** and **Laws**.

- **Atom**: a typed, elementary architectural fact describing what data or states exist, what operations exist, and how they relate.
- **Law**: a property a system must satisfy, expressed as an equation or evaluation condition. Laws cover specifications and external requirements as well as design principles and patterns (such as SOLID or layered architecture), coding conventions, and resource or output constraints.

External API contracts and internal rules—such as one-way layer dependencies or routing all payment calls through a dedicated module—sit in the same formalism. We can also trace relationships between Laws, such as which requirement a design rule supports or whether an alternative structure preserves the same external behavior.

We start by expressing the properties we want to preserve as Laws, observe the corresponding Atoms from source code, and build a geometry from those observations to check Law satisfaction and explore valid changes.

### 2. Independent of languages and frameworks

Atoms and Laws are abstracted from concrete syntax and ecosystems. Extracting facts from code depends on the stack, but the theory and computation above it do not. A Rust service, a TypeScript web app, or a polyglot distributed system can all be analyzed with the same geometry and theorems, so accumulated promises and evidence outlive any single stack.

### 3. Direct correspondence with algebraic geometry and scheme theory

Using algebraic geometry—specifically **scheme theory**—is not a metaphor: structural questions in software engineering map directly to geometric objects.

- **Solution spaces (schemes)**: viewing Laws as equations turns the set of implementations or states satisfying all constraints into a geometric space of solutions.
- **Pull requests as morphisms**: a pull request is not just a text diff; it is a structure-preserving map connecting the space before a change to the space after it. Whether a PR preserves Laws, or whether multiple PRs merge without conflict, becomes a computation on morphism composition and commuting diagrams.
- **Gluing and obstructions (sheaves and cohomology)**: components often pass local checks yet break when integrated. This corresponds directly to gluing local data across overlaps and computing the cohomology obstruction that blocks global assembly.
- **Comparison and transport**: asking whether a coarser view preserves the same diagnosis, or whether earlier guarantees carry forward across an edit, becomes geometric comparison and transport.

This single geometry extends beyond binary pass/fail checks to cover the full solution space, gluing obstructions and repairs, remaining design freedom, missing observations, and safe migration paths.

### 4. Mathematics beneath the surface, computation in the tool

These foundations are developed in [*Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction*](https://arxiv.org/abs/2609.27638), with machine-checked proofs in **Lean**.

One central result, the **Atlas Theorem**, characterizes when coarsening away fine-grained details preserves the diagnosis (whether an obstruction exists) for a chosen set of Laws. Checking whether an authentication code expires before delivery does not require inspecting the HTML styling of the email body; the theorem makes the safe boundary of omission a mathematical condition rather than guesswork.

Engineers using these tools do not need to learn scheme theory or cohomology. The proofs stay beneath the surface, while ArchSig handles code observation and finite computation.

![Source code feeds observation and reading; Lean supports AAT mathematics. Both feed ArchSig, which produces PR verdicts, design candidates, obstructions, and review points.](../../../assets/outreach/software_engineering_rising_sea_workflow_en.png)

## Connecting multiple tools through one geometry

Extending this foundation across verification tools and the full development lifecycle is what I call a Rising Sea for software engineering. Instead of replacing existing tools, we connect each tool's output onto one shared AAT geometry.

| Method | What it contributes to the shared geometry | Kind of evidence connected |
| --- | --- | --- |
| Type checking, static analysis, linters | Types, dependencies, side effects, syntactic facts | Observed facts, proven constraints, counterexamples |
| LLM semantic reading | Candidate meanings in usage context (roles of values, exposed behavior, transactional scope, candidate Laws) | Source-linked reading candidates with provenance |
| Tests and runtime observation | Behavior on specific states and operation sequences | Concrete execution examples, counterexamples, observed values |
| Formal methods (e.g., TLA+) | State transitions, concurrency safety, absence of deadlocks | Model-checking results with assumptions, scope, and counterexample traces |
| Theorem proving | Mathematical properties of structures and computations | Proofs with explicit applicability conditions |

A strict rule applies here: static-analysis facts, LLM hypotheses, test runs, and formal proofs are never collapsed into a single generic "verified" label. Every piece of evidence retains its kind and provenance, and results are composed and reused only where assumptions and shared boundaries align.

The connection also works in both directions. Writing an accurate model from production code has long limited adoption of tools like TLA+. When observed Atoms and Laws already live in a shared AAT geometry, ArchSig can emit TLA+ models for the parts that need concurrency checking, lowering the modeling barrier while keeping the model anchored to the code.

### LLM semantic reading crosses the boundary of static analysis

LLM reading fills a gap that traditional static analysis cannot. Type checkers and static analyzers are rigorous, but they stop at syntax and types; they cannot tell what `status = "pending"` means in a business workflow, which operations form a logical transaction, or whether a flag is part of an external contract.

LLMs can extract this contextual meaning across a codebase, but because their output is probabilistic, it cannot serve as a guarantee on its own. Here, the LLM acts not as the final judge, but as a semantic reader that proposes source-linked candidate interpretations. When multiple interpretations remain consistent with observed facts, we keep all of them and compute over the whole set inside the geometry.

A pull request then becomes a computable object, separating three questions:

| Question | Practical meaning |
| --- | --- |
| Does the PR hold under every consistent interpretation? | Ambiguity does not change the verdict—humans do not need to read this code. |
| Does each interpretation admit a valid change? | Confirming which interpretation is true selects the matching solution. |
| Does one common change hold under every consistent interpretation? | You can proceed safely without resolving the ambiguity first. |

Only when two consistent interpretations yield opposite verdicts does the system surface that exact pair for a human decision.

### A concrete example: making an order-cancellation PR computable

Consider a backend task where an AI agent updates order cancellation in an e-commerce service—canceling a paid order, issuing a refund, and releasing reserved inventory. Suppose the PR touches 15 files and roughly 800 lines of code.

Two Laws must hold:

- Canceling a paid order issues a refund exactly once and releases the inventory reservation.
- An already canceled order is never refunded twice.

Multiple tools cooperate over the shared geometry on this PR:

- **Type checking and static analysis**: establish the call graph, database transaction boundaries, and payment client input/output types as facts.
- **LLM semantic reading**: extracts source-linked candidate meanings for `status = "pending"` in the database and how `retry_token` serves as an idempotency key for the external payment gateway.
- **Tests**: provide concrete execution evidence for normal cancellation and for calling the cancel endpoint twice without double refunding.
- **TLA+ (via ArchSig model generation)**: from those facts and Laws, ArchSig emits a TLA+ model to check concurrency races between a user's manual cancellation and a timeout-triggered automatic cancellation.

Suppose two ambiguities remain in the LLM's reading:

1. **Logging and notification wording**: under every interpretation, the refund count and inventory release Laws still hold. Because all interpretations are safe, humans do not need to read this code.
2. **External payment API behavior for `retry_token`**: the repository alone does not determine whether the gateway returns the previous refund result for the same order ID (*Interpretation A*), or creates a new refund if a fresh token is sent after a timeout (*Interpretation B*). Computation shows Interpretation A is safe, whereas Interpretation B allows a double refund on retry.

Instead of asking a reviewer to inspect all 800 lines, the system isolates the single point where Interpretations A and B diverge and presents a clear choice:

- Confirm that the external gateway follows Interpretation A (or add an integration test to check it).
- Adopt a common change that is safe under both interpretations—such as persisting a unique refund-request record in the database before calling the gateway and using its ID as the fixed idempotency key.

Most of the 800 lines are accounted for by computation, and human attention goes directly to the one decision that determines correctness.

### Beyond verification: design exploration with ArchSig

AAT and ArchSig are not restricted to checking PRs after the fact. Because the geometry represents the full space of valid designs, ArchSig can also explore design options before implementation begins.

Given a set of Laws and the modules open to change, ArchSig computes the shape of the solution space:

- **Scope feasibility**: whether the current edit boundary admits any solution, and how far the scope must widen before solutions appear.
- **Necessity vs. freedom**: which constraints every valid design must satisfy, and which choices remain open to the team.
- **Grounded design selection**: selecting for simplicity or maintainability from candidates already shown to satisfy the Laws.

We observed this in an experiment on **Saleor**, an open-source e-commerce platform, examining a feature to release funds held on incomplete checkouts. Allowing edits only to the scheduled job (`task`) or even to payment processing (`payment`) yielded zero valid solutions. Widening the scope to include the boundary shared with order processing immediately produced eight valid design candidates. Sharing one concurrency protocol across order, payment, and fund-release flows was mandatory in all eight; meanwhile, three independent binary choices—including row locking versus optimistic version checking—remained free ($2 \times 2 \times 2 = 8$ combinations).

### Carrying evidence forward across changes

For every verdict, the system records the code version, Laws, observation provenance, and evidence dependencies. When code or requirements change later, verification does not restart from scratch: only conclusions affected by changed observations are recomputed. Wherever a meaning-preserving comparison holds, evidence established on the previous version is carried forward directly to the new code (*transport*).

## How this changes AI-era engineering

Connecting multiple tools and stages—design, task splitting, implementation, review, integration, and migration—through one geometry enables four practical shifts.

### 1. Parallel agent development and semantic merge

When multiple AI agents work in parallel, branches often pass individual tests yet break system invariants when merged. On a shared geometry, teams can verify solution existence before starting work and split tasks with explicit compatibility conditions on shared boundaries. At integration time, rather than reconciling raw line diffs alone, computation can determine Law-preserving merge orders, semantic conflicts, and repairs.

### 2. Moving long-term value from lines of code to promises, observations, and evidence

As AI lowers the cost of generating code, raw lines of code matter less as a durable asset than what the software promises to preserve and why its structure holds. Across stateless AI agent sessions, teams can hand off exact Laws, observations, evidence, and open questions instead of lossy chat summaries. Architecture Decision Records (ADRs) become live artifacts that can be recomputed when assumptions change, preserving continuity even across full rewrites.

### 3. Choosing designs for future change freedom

When working prototypes are fast to build, the meaningful difference between designs lies in how well they absorb requirement changes, data migrations, and mixed versions. By declaring anticipated families of future changes up front, teams can compare candidate designs on which changes remain feasible, how far edits propagate, and where integration obstructions arise—turning modularity, coupling, compatibility, and technical debt into computations over future freedom.

### 4. Supporting a broader set of builders with reliability

AI enables people outside traditional software engineering to build software, yet evolving an initial prototype without breaking existing behavior remains difficult. Users should not need to learn algebraic geometry or formal methods: they state the promises and goals they care about and answer a small number of decisive questions, while computation beneath the surface handles consistency, integration, and migration.

## Beyond the foundational paper: five research goals

Building on the mathematical foundation in the *Rising Sea* paper, this program pursues five core research goals:

1. **Representation and correspondence**: map the facts and properties handled by static analysis, LLM reading, tests, and TLA+ into the shared geometry, and prove exact conditions under which verdicts correspond faithfully.
2. **Composing evidence from parts to wholes**: establish conditions for assembling system-wide conclusions and evidence from multiple tools and local scopes, deriving obstructions and repairs from the same geometry.
3. **Sufficient observation**: characterize how much information and which views are sufficient for Law evaluation, change verification, and design-space exploration.
4. **Bridging to finite computation**: derive computable finite presentations from general scheme-theoretic geometry, proving termination, completeness, and faithful reconstruction.
5. **Maintaining evidence across change**: formalize how evidence is transported, re-observed, and recomputed as code and Laws evolve, while keeping the link between code and mathematical inputs verifiable.

Alongside the theory, practical adoption requires low-friction ingestion from existing tools so that Laws and observations accumulate naturally during everyday changes.

## Closing

No matter how quickly AI generates code, a binary choice between reading every line and shipping unchecked will not sustain complex software over time.

Placing one geometry built from Atoms and Laws beneath existing tools connects the rigor of static analysis, the semantic reach of LLMs, the concreteness of tests, and the concurrency checks of formal methods without erasing provenance. Making pull request verification and design exploration computable lets humans focus on the few decisions that genuinely require human judgment.

## References

- [*Foundations of Algebraic Architecture Theory (Rising Sea)* (arXiv:2609.27638)](https://arxiv.org/abs/2609.27638)
- [AAT / ArchSig Project Repository](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
