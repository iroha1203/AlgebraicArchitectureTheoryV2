---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Announcing ArchSig v0.6.0 — Making the Properties You Care About Computable",
  "title": "Announcing ArchSig v0.6.0 — Making the Properties You Care About Computable | iroha1203.dev",
  "description": "Introducing ArchSig v0.6.0: a language-agnostic Rust CLI powered by the SHIGURE engine and Unified DSL to verify, plan observations, compute repairs, and compose parallel PRs.",
  "dateStr": "2026-12-12",
  "tags": [
    "ArchSig",
    "Release",
    "SHIGURE"
  ],
  "cover": "/assets/outreach/archsig_v060_cover.jpg",
  "ogImage": "/assets/outreach/archsig_v060_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 126,
  "subtitle": "A language-agnostic Rust CLI powered by the SHIGURE engine and a Unified DSL to verify, plan observations, repair, and compose software architecture.",
  "relatedPapers": [
    "shigure"
  ],
  "series": "archsig-advent-2026",
  "seriesOrder": 1,
  "seriesLabel": "ArchSig Advent Day 1",
  "hashnodeUrl": "https://blog.iroha1203.dev/announcing-archsig-v0-6-0"
}
---

Today, I am releasing **ArchSig v0.6.0**.

**ArchSig** is a language-agnostic Rust CLI tool that lets you codify the **properties you want to preserve** in your codebase as **Laws**, and then verify them, plan what to inspect next, compute minimal repairs, and check whether parallel PRs compose safely—all within one coherent engine.

---

## 1. Vision: A New Way to Build Software

AI now writes code faster than humans can read it. The real bottleneck in software engineering has shifted from **"how do we write this?"** to **"how do we know we haven't broken what must stay true?"**

Having humans carefully read every single diff no longer scales. On the other hand, delegating architectural integrity checks purely to probabilistic LLM reviews leaves room for missed edge cases and hidden conflicts across parallel pull requests.

ArchSig proposes a new division of labor: **code reading and implementation belong to AI and static analysis; architectural calculation belongs to a mathematical engine.**

1. **Codify the properties you want to preserve** — Write specifications, architectural rules, and invariants on one language-agnostic foundation as **Laws**.
2. **Separate reading from calculation** — Let LLMs and static analyzers read the code, while the **SHIGURE engine** handles verification, repair search, and merge compatibility without guesswork.
3. **Compute before you change** — Just as civil engineering has structural mechanics, software design deserves tools that calculate feasibility and impact directly instead of relying on trial and error.

Best of all, you do not need to write math or formal syntax from scratch. You can start casually from a single PRD and an existing repository.

---

## 2. ArchSig v0.6.0 at a Glance

Here is the overall architecture of ArchSig v0.6.0:

![ArchSig v0.6.0 Architecture](../../../assets/outreach/archsig_v060_architecture_en.png)

Facts gathered from users, source code, and existing static analyzers are recorded into a **Unified DSL**—either through an AI coding agent using the six bundled SKILLs, or directly via the CLI. ArchSig type-checks these inputs and runs them through the **SHIGURE engine**, producing deterministic three-valued verdicts (`established`, `refuted`, or `undetermined`), auditable `evidence`, and structured `next_actions`. Whenever concurrency or deadlock checking is needed, ArchSig also integrates bidirectionally with TLA+ (TLC).

To understand ArchSig, you only need six core concepts:

| Concept | Everyday Engineering Term | Role |
| --- | --- | --- |
| **ArchSig** | Architecture verification CLI | Single-binary Rust CLI powered by the SHIGURE engine |
| **SHIGURE Engine** | Algebraic & constraint solver | Rust implementation of SHIGURE (the latest AAT); computes checks, repairs, merges, and observation plans |
| **Atom Definition** (`*.atoms`) | Schema | Language-independent declarations of types, fields, ownership, and relations |
| **Atom** | Observed fact | A single fact about code anchored to 1-based file line ranges and its acquisition method |
| **ArchMap** (`*.archmap`) | Observation snapshot | A snapshot holding confirmed facts, conflicting candidates, alternative interpretations, and traces |
| **Law** (`*.law`) | Design rule | Declarations of properties to preserve (invariants, operations, allowed changes, correspondences, and migrations) |

---

## 3. The Centerpiece: The SHIGURE Engine — Computing the Geometry of Architecture

The centerpiece of v0.6.0 is the **SHIGURE engine**: a solver that constructs the **geometry of your software architecture**—its objects, correspondences, local structures, and solution spaces—from your Laws and observed Atoms, and computes every question uniformly on that geometry.

Most verification tools stop at a pass/fail checker. Treating architecture as a geometric object opens up a fundamentally richer set of answers:

- **Compute the structure of the solution space**: Where do valid repairs exist, and how many degrees of freedom do you have?
- **Pinpoint why a fix is impossible (obstructions)**: Why can't your current change scope satisfy the rules? For instance, a constraint system may have fractional solutions over the rationals yet have *no* valid integer solution for discrete quantities like worker counts—SHIGURE detects that structural obstruction directly.
- **Glue local changes into a global whole**: Can changes developed independently across teams or PRs be merged without breaking invariants? If not, what blocks the merge?
- **Compute the minimal next observation**: Without reading the entire repository up front, which missing facts actually need to be inspected to settle the verdict?

### From the *Rising Sea* Paper to SHIGURE

Under the hood, the SHIGURE engine implements **SHIGURE**, the latest evolution of **Algebraic Architecture Theory (AAT)** built on top of the foundational paper [*Rising Sea*](https://arxiv.org/abs/2609.27638v1).

SHIGURE rebuilds the mathematical foundation of software architecture using schemes and stacks from modern algebraic geometry. These are not decorative metaphors: they are the exact machinery needed to compute over real-world engineering complexities—integer constraints, partial observations, competing interpretations, and gluing across services. After years of developing the theory and formalizing proofs in Lean, v0.6.0 brings that general theory into a fast, standalone Rust engine ready for everyday engineering.

---

## 4. Eight Things That Make ArchSig v0.6.0 Different

Here are eight practical strengths of ArchSig v0.6.0. Over the rest of this Advent Calendar, we will dive deep into each of them.

### 1. Completely Independent of Programming Languages and Frameworks
ArchSig intentionally avoids embedding language-specific parsers or AST analyzers. By separating **observation** (existing static analysis + LLM code reading) from **calculation** (the SHIGURE engine), a single schema (`*.atoms`) and a single set of Laws (`*.law`) can verify consistency across polyglot monorepos and multi-language microservices—TypeScript, Python, Go, Rust, YAML, and beyond—without waiting for parser support.

### 2. LLM Semantic Reading Captures What Static Analysis Cannot
Traditional static analyzers excel at syntax, types, and call graphs, but they cannot read business intent, usage context, or implicit domain assumptions.

ArchSig lets you combine mechanically verified facts from compilers and linters (`static_analysis`) with semantic observations extracted by LLMs (`llm_candidate`), while strictly preserving how each fact was obtained. That brings business specifications and design intent into the exact calculations of the SHIGURE engine.

### 3. Fast, Zero-Runtime, Single-Binary Rust CLI
No Python, Node.js, or Java runtime is required. ArchSig ships as a single cross-compiled binary for macOS (universal), Linux (x86_64 and arm64), and Windows (x86_64).

By default, every command prints a deterministic single-line JSON response (`archsig.response/1`) for seamless scripting and CI integration, while `-H` prints a clean human-readable summary.

### 4. Source Code as the Single Source of Truth (Preventing Model Drift)
A classic pain point of formal methods is model drift: the formal spec matches the code on day one, then quietly goes stale as the codebase evolves.

ArchSig keeps the **source code itself** as the Single Source of Truth. Every observed Atom is anchored to 1-based file line ranges (`@ "rel/path:L1-L2"`), and `archsig.lock` automatically tracks content hashes and freshness. Pure line shifts from edits are relocated safely, while real content changes narrow down exactly which rules need re-verification.

### 5. Observation Planning Without Reading the Entire Codebase
When facing a large repository or an undocumented legacy system, reading everything before modeling is unrealistic.

ArchSig evaluates what is already known even when fields remain unobserved. Whenever missing data prevents a final answer, ArchSig never guesses `0` or `false`—instead, it computes the **minimal next locations to inspect** so you can settle the verdict with minimum effort. It also supports adaptive observation plans across competing interpretations, public-boundary sufficiency checks, and minimal model recovery from input/output traces.

### 6. AI-Native Design & Six Bundled SKILLs (Start from a Single PRD)
ArchSig is built from the ground up to collaborate with AI coding agents. Agents follow `next_actions` to iterate on observations and re-checks automatically, surfacing only key design decisions to humans.

Every release archive includes **six ready-to-use SKILLs**:

- **`archsig-help`**: Read-only guide that recommends the right SKILL and workflow for your goal.
- **`archsig-spec-check`**: Checks whether code conforms to PRDs, specs, design rules, or coding conventions.
- **`archsig-diff-check`**: Checks PRs and local diffs for rule conformance and impact.
- **`archsig-design-explore`**: Explores repairs, design trade-offs, resilience to future requirements, and staged migrations.
- **`archsig-visualize`**: Generates interactive HTML visualizations combining code structure (Layer 1) and geometry (Layer 2+).
- **`archsig-observe`**: Full-featured integrated SKILL covering large-scale modeling, TLA+ workflows, and all 16 commands.

You never have to hand-write math or DSL files to get started—just hand a PRD and your repository to your AI agent.

### 7. Standalone Out of the Box, Yet a Hub for Existing Tools
ArchSig runs completely standalone as a single binary, while also acting as a hub that coordinates specialized tools:

- **Upstream (Static Analysis + LLM Reading)**: Ingests facts from type checkers, linters, LLMs, and specifications with distinct provenance. When sources disagree, ArchSig computes the minimal conflict set and ranks what humans should inspect first.
- **Downstream (Bidirectional TLA+ / TLC Integration)**: For concurrency, interleavings, and deadlock checks where bounded model checking shines, ArchSig automatically exports TLA+ specs (`.tla` / `.cfg`) and ingests TLC pass results or counterexample traces back with full provenance—no hand-maintained TLA+ copies required.

### 8. Beyond Bug-Finding: 16 Commands That Compute the Next Step
Finding a violation is only step one. ArchSig connects rule checking, observation planning, repair search, design comparison, parallel PR merge checks, internal refactoring equivalence, staged rollouts, conflict triage, and impact analysis across 16 unified commands. We will walk through these workflows in detail starting from Day 5.

---

## 5. The Expressive Core: A Language-Agnostic Unified DSL

In ArchSig v0.6.0, every workspace input shares one consistent syntax and type system—the **Unified DSL**:

- `archsig.workspace`: Workspace configuration (root directory, schemas, Laws, ArchMaps, and solver limits)
- `*.atoms`: **Atom Definitions** (schemas)
- `*.law`: **Laws** (properties to preserve and allowed changes)
- `*.archmap`: **ArchMaps** (observed facts, conflicting candidates, interpretations, and traces)
- `archsig.lock`: CLI-managed freshness lock (byte spans and excerpt hashes)

### Expressive Enough for Real-World Architecture
The Unified DSL supports exact numeric types without rounding error (integers `Z`, rationals `Q`, prime fields `Fp`), algebraic data types (`data`), sets (`Set`) and maps (`Map`), references (`Ref`) and ownership (`Owned`), directed graph edges (`arrow`), quantifiers (`forall` / `exists`), and pattern matching (`match` / `when`).

Laws are built from seven primitives—`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, and `migration`—letting you express business invariants, public API boundaries, allowed repairs, cross-service correspondences, and staged migrations in one grammar. To keep trust boundaries clear, every fact records both its **status** (observed from code, specified, or proposed) and its **acquisition method** (static analysis, LLM reading, runtime observation, or human adoption).

---

## 6. Seeing "Computable Architecture" in Action

To see what computable architecture feels like in practice, let's walk through a **game mission system and data-structure refactor**.

![Demo Setup: Game Mission System & Data Structure Refactor](../../../assets/outreach/archsig_v060_mission_setup_en.png)

### Scenario: Mission Progression Rules and a Progress-Storage Refactor

Imagine refactoring a game's seasonal mission system (`MissionBoard`). Two things must remain true:

1. **Preserve mission unlock order and reward caps**
   - Missions progress through tiers (`Tutorial` → `Main` → `Daily` → `Boss`) connected by unlock prerequisites.
   - We must prevent broken reverse dependencies (such as requiring a `Boss` clear to unlock a `Tutorial`), keep every mission aligned with the board's current schema revision, and enforce per-tier reward caps.
2. **Swap the internal progress storage layout without changing the public client API**
   - Player progress was previously stored as a flat cumulative counter (`legacy_counter`).
   - For the new season, we want to store progress as 2-unit milestone steps (`milestone_step`), while keeping the public client API (`claimed_reward` and `remaining_quota`) completely unchanged.

Here is how we express this in the Unified DSL (`schemas/mission.atoms` and `laws/mission.law`):

```text
// schemas/mission.atoms
// Declares what facts we observe from code/data and their types
schema MissionSchema version 1 {
  // Mission progression tiers (algebraic data type)
  data Tier "mission progression tier" {
    Tutorial "onboarding mission";
    Main "main story mission";
    Daily "repeatable daily mission";
    Boss "endgame boss mission";
  }

  // Seasonal mission board
  entity MissionBoard "season mission board" {
    schema_rev: Z "data structure revision";
    missions: Set<Owned<Mission, self>> "owned mission definitions"; // missions owned by this board
    active_flags: Set<Text> "enabled feature flags";
    max_reward: Map<Tier, Z> "reward ceiling per tier";              // per-tier reward caps
  }

  // Individual mission (owned by MissionBoard)
  entity Mission owned by board: MissionBoard "single mission entry" {
    tier: Tier "progression tier";
    reward: Z "reward points";
    host: Ref<MissionBoard> "owning board reference"; // back-reference to parent board
  }

  // Directed unlock dependency (clearing `from` unlocks `to`)
  arrow Prerequisite owned by board: MissionBoard "directed unlock dependency" {
    from: Mission;
    to: Mission;
  }

  // Player progress storage (public API fields + old/new internal storage fields)
  entity ProgressRecord "player progress storage layout" {
    claimed_reward: Q "public API: claimed reward points";          // public API
    remaining_quota: Q "public API: remaining season quota";        // public API
    legacy_counter: Q "old internal layout: flat counter";          // old layout
    milestone_step: Q "new internal layout: 2-unit milestone step"; // new layout
  }
}
```

```text
// laws/mission.law
// Declares properties to preserve and allowed repairs on MissionBoard
law MissionRules using MissionSchema {
  // Helper view mapping each tier to an integer rank
  view tier_rank(t: Tier): Z = match t {
    Tier.Tutorial => 0;
    Tier.Main => 1;
    Tier.Daily => 2;
    Tier.Boss => 3;
  };

  // Invariant: mission graph and reward caps stay valid
  invariant required mission_integrity(b: MissionBoard) {
    // Every prerequisite must respect tier order and forbid Boss -> Tutorial reversal
    (forall p in owned<Prerequisite>(b).
      tier_rank(p.from.tier) <= tier_rank(p.to.tier)
      and not (p.from.tier == Tier.Boss and p.to.tier == Tier.Tutorial))
    // Every mission matches the board revision and stays within its tier reward cap
    and (forall m in b.missions.
      m.host.schema_rev == b.schema_rev
      and m.reward <= b.max_reward[m.tier])
    // Required feature flag "core_loop" must be enabled
    and (exists f in b.active_flags. f == "core_loop")
  }

  // Allowed change: keep tier and parent board fixed; only adjust reward
  change adjust_reward(m: Mission) {
    fix m.tier;
    fix m.host;
    allow m.reward = 100 cost 1;
  }
}

// Old internal storage layout (LegacyLayout)
law LegacyLayout using MissionSchema {
  // Public client API boundary that must remain unchanged
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  // Old layout: flat counter equals claimed reward; total quota is 100
  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - r.legacy_counter == 0
    and r.legacy_counter + r.remaining_quota == 100
  }
}

// Broken new layout (MilestoneLayoutBroken: total quota mistakenly set to 120)
law MilestoneLayoutBroken using MissionSchema {
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - 2 * r.milestone_step == 0
    and 2 * r.milestone_step + r.remaining_quota == 120
  }
}

// Valid new layout (MilestoneLayoutValid: 2-unit steps preserving total quota 100)
law MilestoneLayoutValid using MissionSchema {
  expose client_api(r: ProgressRecord) {
    reads r.claimed_reward, r.remaining_quota;
    observe_cost r.remaining_quota = 1;
  }

  invariant required quota_conservation(r: ProgressRecord) {
    r.claimed_reward - 2 * r.milestone_step == 0
    and 2 * r.milestone_step + r.remaining_quota == 100
  }
}
```

### Computation 1: Catching a Broken Dependency Graph (`verify`)

Suppose a Season 2 data update accidentally introduces a reverse prerequisite from `m_dragon` (`Boss`) to `m_intro` (`Tutorial`) in snapshot `v_bad_dep`:

```text
$ archsig verify --snapshot v_bad_dep -H
[REFUTED] verify (h_ver_c68cd66f994b) — exit 1
Summary: 1 invariant violation(s) found on snapshot `v_bad_dep`: invariant `MissionRules.mission_integrity` violated at b=@v_bad_dep/board1

Findings (1):
  1. [violation / blocking] invariant `MissionRules.mission_integrity` violated at b=@v_bad_dep/board1 (invariant_violated)
     at game/missions/season2.json:1-10 [observed / llm_candidate]
```

ArchSig evaluates the quantified graph invariant (`forall`) and pattern match (`match`), immediately flagging the structural violation along with the 1-based source file line range (`game/missions/season2.json:1-10`).

### Computation 2: Computing a Minimal-Scope Repair (`solve`)

Next, suppose `m_intro` (`Tutorial`) has its reward bumped to `250`, exceeding the `Tutorial` cap of `100` (`v_reward_over`). Keeping `tier` and `host` fixed, we ask ArchSig to compute valid repairs:

```text
$ archsig solve --change MissionRules.adjust_reward --snapshot v_reward_over -H
[ESTABLISHED] solve (h_sol_f2a0e0a0c6c0) — exit 0
Summary: MissionRules.adjust_reward: found 2 finite repair candidate(s) (unique=false, 1 minimal scope(s)); #0: m_dragon.reward=500, m_intro.reward=100

Candidates (2):
  #0: [repair] m_dragon.reward=500, m_intro.reward=100 (cost=1)
     changes: m_dragon.reward=500, m_intro.reward=100
  #1: [repair] m_dragon.reward=100, m_intro.reward=100 (cost=2)
     changes: m_dragon.reward=100, m_intro.reward=100

Next Actions (1):
  - [ask_human: choose_among_solutions] options=[#0, #1]
    2 finite repair candidates satisfy all targets; choose one
```

ArchSig separates the minimal-scope repair (`#0`, `cost=1`, touching only `m_intro.reward`) from the broader change (`#1`, `cost=2`).

### Computation 3: Verifying Safe Internal Data-Layout Replacement (`compose --internal-replace`)

Now for the formal-methods highlight: can we swap the internal progress storage from `LegacyLayout` to a new layout while keeping the public `client_api` (`claimed_reward`, `remaining_quota`) completely equivalent?

First, let's test the broken refactor (`MilestoneLayoutBroken`, where the quota accidentally changed from `100` to `120`):

```text
$ archsig compose --internal-replace \
    --expose LegacyLayout.client_api \
    --before-law LegacyLayout --after-law MilestoneLayoutBroken -H
[REFUTED] compose (h_cmp_10c0a4c7c12e) — exit 1
Summary: internal-replace `LegacyLayout` -> `MilestoneLayoutBroken`: refuted

Scope: exact_algebraic_model | backends=[open_repair] | freshness=fresh | bounded=true | verified=false
```

Because the relation visible through `client_api` diverges from the old layout, ArchSig blocks the refactor with **`[REFUTED]`**.

Now let's test the fixed layout (`MilestoneLayoutValid`):

```text
$ archsig compose --internal-replace \
    --expose LegacyLayout.client_api \
    --before-law LegacyLayout --after-law MilestoneLayoutValid -H
[ESTABLISHED] compose (h_cmp_1722ef2e3fdf) — exit 0
Summary: internal-replace `LegacyLayout` -> `MilestoneLayoutValid`: established

Candidates (1):
  #0: [internal_replace_equivalence] shared relations match between `LegacyLayout` and `MilestoneLayoutValid`

Scope: exact_algebraic_model | backends=[open_repair] | freshness=fresh | bounded=true | verified=true
```

Even though the internal representation changed from `legacy_counter` to `2 * milestone_step`, ArchSig computes that the relations visible through the public API match (`shared relations match`) and returns **`[ESTABLISHED]`**.

Here is a visual summary of all three computations:

![Game Mission Design Demo — 3 Computations by ArchSig](../../../assets/outreach/archsig_v060_mission_demo_en.png)

On the exact same Unified DSL and SHIGURE engine, you can seamlessly scale up to minimal observation plans for missing data, parallel PR merge checks, zero-downtime staged migrations, and bidirectional TLA+ model checking.

---

## 7. How ArchSig Compares

Here is where ArchSig sits relative to other major engineering approaches:

| Approach | Primary Target | What It Makes Software |
| --- | --- | --- |
| **Static Analysis (Linters, Type Checkers)** | Source code | **Analyzable** |
| **Formal Methods (TLA+, Alloy, etc.)** | Formal specs & state transitions | **Verifiable** |
| **Lean Theorem Proving** | Mathematical propositions | **Provable** |
| **SHIGURE Engine (ArchSig)** | Architecture (Laws & observations) | **Computable** |

Beyond coexisting as a hub with these tools, ArchSig brings three clear advantages:

- **Reach beyond linters and static analysis**: By combining static-analysis facts with LLM semantic reading, ArchSig captures business intent, usage context, and implicit assumptions across languages—far beyond syntax and types.
- **Dramatically lower adoption barrier than traditional formal methods**: No separate hand-maintained formal models that drift from code. ArchSig keeps the source code as the Single Source of Truth and lets you start from a single PRD via bundled SKILLs.
- **End-to-end calculation, not just error reporting**: Instead of stopping at a list of warnings, one unified engine computes repairs, safe internal refactors, parallel PR composition, and minimal observation plans.

### Proved in Lean, Delivered by the SHIGURE Engine

Notice that **Lean** and the **SHIGURE engine** in the table above are not rivals—they reinforce each other:

- **Lean (proving the theory)**: Formalizes the general definitions and theorems of AAT / SHIGURE, guaranteeing mathematical soundness.
- **SHIGURE Engine (fast calculation in practice)**: Implements calculation algorithms grounded in that proved general theory in Rust, shipping them to daily engineering workflows through ArchSig.

You do not need to write Lean proofs for every project. Because the general theory is proved once in Lean and reused across the engine, developers get exact calculations and auditable `evidence` through ordinary CLI commands.

---

## 8. Download and Get Started

Pre-built binaries for ArchSig v0.6.0 are available on GitHub Releases:

- **Release page**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0

### Release Archives (4 Platforms, Zero External Runtimes)

| Platform | Archive |
| --- | --- |
| macOS (universal) | `archsig-v0.6.0-macos-universal.tar.gz` |
| Linux x86_64 | `archsig-v0.6.0-linux-x86_64.tar.gz` |
| Linux arm64 | `archsig-v0.6.0-linux-arm64.tar.gz` |
| Windows x86_64 | `archsig-v0.6.0-windows-x86_64.zip` |

No additional runtime installation is required. Extracting an archive gives you everything in one bundle:

- `bin/archsig` (`bin/archsig.exe` on Windows)
- `skills/` (6 bundled AI agent SKILLs + shared references + practical scenario assets)
- `manual/` (full 7-chapter user manuals in English and Japanese)
- `README.md` / `README.jp.md` / `WHY_ARCHSIG.md` / `WHY_ARCHSIG.jp.md` / `LICENSE`

### Two Ways to Start

1. **Recommended: Start casually with the bundled SKILLs**
   Load `skills/` (keeping `skills/_shared/` alongside each SKILL folder) into your AI coding agent. Start with **`archsig-help`** if you want guidance on where to begin, or **`archsig-spec-check`** to test whether your codebase conforms to a PRD or design rule.
2. **Try the CLI directly**
   Verify the binary and run the bundled 31-case scenario verification suite in a temporary directory:

```sh
./bin/archsig version
./bin/archsig help

# Verify all 31 bundled scenario cases in an isolated temp directory
sh skills/_shared/scripts/verify-assets.sh ./bin/archsig /tmp/archsig-verify-assets
```

Across the **v0.6.x** series, ArchSig maintains I/O compatibility across the Unified DSL, the 16 CLI commands, and the `archsig.response/1` response format.

---

## 9. Coming Up: The 14-Day ArchSig Advent Calendar 2026

Over the next 13 days, we will unpack every topic introduced today in depth:

| Day | Date (JST) | Stage | Topic (Planned) |
| ---: | --- | --- | --- |
| **1** | **Dec 12 (Sat)** | **Release** | **Announcing ArchSig v0.6.0 (This Post)** |
| 2 | Dec 13 (Sun) | Philosophy | AI-Driven Development Meets Formal Methods |
| 3 | Dec 14 (Mon) | Engine I | Inside the SHIGURE Engine (Part 1: The Mathematics) |
| 4 | Dec 15 (Tue) | Engine II | Inside the SHIGURE Engine (Part 2: The Rust Implementation) |
| 5 | Dec 16 (Wed) | Use Case I | Exploring Designs Before Writing Code |
| 6 | Dec 17 (Thu) | Use Case II | Verifying and Repairing an Implementation with the Same Law |
| 7 | Dec 18 (Fri) | Use Case III | Merging Tests Without Missing Bugs |
| 8 | Dec 19 (Sat) | Use Case IV | When to Refactor and When to Redesign |
| 9 | Dec 20 (Sun) | Use Case V | Preventing "Passes Alone, Breaks on Merge" |
| 10 | Dec 21 (Mon) | Use Case VI | Tackling Undocumented Legacy Code (Ariadne's Geometry) |
| 11 | Dec 22 (Tue) | Use Case VII | Model Checking Without Hand-Writing TLA+ |
| 12 | Dec 23 (Wed) | Special | ArchSig Cup — Card Magic and Music with ArchSig |
| 13 | Dec 24 (Thu) | Paper | Deep Dive into the New ArchSig Paper |
| 14 | Dec 25 (Fri) | Finale | Looking Back on a Year of AAT |

Tomorrow on **Day 2**, we explore **AI-Driven Development Meets Formal Methods**—why the AI coding era makes a mathematical calculation kernel more essential than ever.

---

## Closing

The title of our foundational paper, [*Rising Sea*](https://arxiv.org/abs/2609.27638v1), draws from the idea of the "rising sea": raising the level of abstraction to grasp the underlying structure so that hard individual problems are submerged under the water.

Rather than cracking each engineering puzzle one by one by brute force, capturing the larger structure of software architecture turns verification, repair, parallel PR merging, and safe data-structure replacement into local solutions on one shared foundation. ArchSig v0.6.0 is our first concrete step toward putting that idea into everyday engineering hands.

The source code, mathematical theory, Lean formalization, and full user manuals are all open-source in the repository:

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0

Give it a try—drop the bundled SKILLs into your favorite AI coding agent, or unpack a release archive and run `./bin/archsig version`. Feedback, questions, and "can I express this property as a Law?" ideas are always welcome.

Enjoy the 14 days of the ArchSig Advent Calendar!
