# ArchSig v0.6.1

[日本語版はこちら](README.jp.md)

**ArchSig** lets you encode the properties you want to preserve in your software as **Laws**, then computes current consistency and feasible changes from source-code observations.

For full walkthroughs, use cases, and command references, see the [English Manual](manual/en/README.md). To understand how ArchSig and the SHIGURE engine differ from static analysis, formal methods, and Lean theorem proving, see [Why ArchSig?](WHY_ARCHSIG.md).

## Core Capabilities

1. **Verify properties you want to preserve (requirements, business specs, design rules, coding conventions)** — `archsig verify` / `archsig plan-obs`
   - Check business invariants (such as discount caps, invoice/balance equations, or state-transition preconditions), public API compatibility boundaries, cross-service data consistency, and design or coding conventions against observed code facts (**Atoms**).
   - Violations include 1-based source line ranges and auditable evidence. When required observations are missing, ArchSig never guesses—it returns `undetermined` with the minimal observations needed next (`plan-obs`), and also derives Evaluator-verified Law-driven QA test specifications and coverage diagnostics (`plan-obs --test-cases` / `--coverage`).
2. **Check multi-PR / concurrent change consistency and compose models** — `archsig compose`
   - Determine whether changes from multiple concurrent PRs, teams, or AI agents can merge without violating preserved properties (`--merge`).
   - Also supports assembling independently observed team/service models (`--assemble`), verifying internal replacements behind a fixed public boundary (`--internal-replace`), and validating staged migration plans (`--migrate`).
3. **Search for code repair candidates and verify diffs incrementally** — `archsig solve` / `archsig diff`
   - Declare what must stay fixed and what may change in your Law, and ArchSig searches for concrete candidates that satisfy all constraints (including bounded integer difference inequalities, `Q` strict inequalities, structural reuse via `--from`, and minimal linear realization / reconstruction handles).
   - Enumerate multiple solutions, optimize for minimal change scope or cost (`--optimize`), diagnose unsatisfiable constraints or inspect why an assignment fails (`--diagnose` / `--why-not`), check resilience against future requirements (`--future-req`), analyze PR/file impact (`diff --impact --changed -`), and run single-pass incremental re-verification (`verify --from-diff`).
4. **Integrate with TLA+ and existing static analysis tools** — `archsig triage` / `archsig tla`
   - **Static analysis intake**: Ingest mechanically confirmed facts from compilers, type checkers, or linters into **ArchMaps (observation data)** with `static_analysis` provenance, and prioritize conflicts against specifications or LLM reading candidates (`archsig triage`).
   - **TLA+ (TLC) round-trip integration**: Export guarded state transitions and multi-entity / multi-subject concurrent behaviors (`--op`, `--state-constraint`, `--eventually`/`--fairness`, `--from-mapping`) to TLA+ (`archsig tla export`) for bounded model checking with TLC, and ingest pass results, safety/deadlock/liveness counterexample timelines, or `TypeOK` bound-exceeded diagnostics back with provenance (`archsig tla ingest`).

## Key Characteristics (How ArchSig Differs)

- **Language- and framework-agnostic**: By intentionally omitting built-in language parsers and separating observation (existing static analyzers + LLM reading) from the computation core, ArchSig achieves freedom beyond language- or framework-specific boundaries. Multi-language repositories (TypeScript, Python, Go, Rust, etc.) and cross-microservice systems can be verified consistently under the same schemas (**Atom definitions**) and Laws.
- **Fast single-binary Rust CLI with cross-compilation support**: Runs fast as a standalone Rust binary with no external runtime (no Python, Node, or Java required), and cross-compiles cleanly for Linux, macOS, Windows, CI pipelines, and AI agent environments.
- **Expressive Law DSL—model whatever you can write**: The Unified DSL (`*.atoms`, `*.law`, `*.archmap`) provides exact numeric types (`Z`, `Q`, `Fp`), algebraic data types, sets and maps, references and ownership, quantifiers, and conditionals across 7 Law primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`). Rather than being limited to a fixed rule catalog, you can encode any property expressible in the DSL.
- **LLM-assisted code reading captures semantics beyond static analysis**: Through the bundled ArchSig SKILL suite (**7 SKILLs**: `archsig-spec-check`, `archsig-diff-check`, `archsig-design-explore`, `archsig-test-design`, `archsig-visualize`, `archsig-observe`, and `archsig-help`), an AI agent records code usage context, business intent, and implicit assumptions as `llm_candidate` observations. Mechanically confirmed facts (`static_analysis`) and semantic observations can be cross-checked while keeping fact status and acquisition method strictly separated.
- **SHIGURE engine grounded in AAT / SHIGURE**: Consistency checks, repair search, reconstruction, and multi-change composition are computed rigorously by the **SHIGURE engine** (the Rust implementation of **SHIGURE**, the latest edition of AAT incorporating schemes and stacks)—not left to LLM guesswork—with inspectable audit evidence (`evidence`) and no silent approximations.
- **Source code as the Single Source of Truth (SSOT) to prevent model-code drift**: Source code is the SSOT for the current implementation. Observed facts carry exact file line ranges, `archsig.lock` automatically tracks file hashes and freshness, and post-edit impact analysis and re-observation keep the model synchronized with code—preventing the drift common in standalone formal methods. ArchSig also self-hosts its own architectural discipline in `tools/archsig/self_model/`.

| Approach | Primary Strength | How ArchSig Differs |
| --- | --- | --- |
| **Linters / static analyzers** | Mechanical checks of language-specific syntax, types, and static structure | Uses a language-agnostic Law DSL and LLM reading to verify business specs, multi-PR merging, and repair candidates—while ingesting static-analyzer output as input. |
| **Standalone LLM code review** | Flexible code reading and contextual understanding | Splits responsibilities: LLMs handle semantic reading while the SHIGURE engine performs exact consistency, repair, and merge calculations with reproducible audit evidence. |
| **Standalone formal models** | Rigorous verification of abstract specifications | Treats source code as the SSOT with `archsig.lock` freshness tracking and re-observation to prevent drift—and bridges bidirectionally to TLA+ when needed. |

## Getting Started

### Build from Source

Run from the repository root with a Rust toolchain that supports Rust 2024 edition:

```bash
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig/target/release:$PATH"
archsig version
```

(Omit `--release` for a debug build under `tools/archsig/target/debug`.)

### Recommended: Start with the Bundled SKILLs

For real repositories, the fastest path is to load the bundled ArchSig SKILLs (keeping `skills/_shared/` alongside the SKILL directories) into your AI coding agent and pick the SKILL that fits your task:

- **Not sure where to start?**: [archsig-help](skills/archsig-help/SKILL.md) (read-only advisor that recommends the best SKILL, DSL primitives, and commands)
- **Check code against specs, PRDs, or coding rules**: [archsig-spec-check](skills/archsig-spec-check/SKILL.md)
- **Check a PR or local diff against an existing workspace**: [archsig-diff-check](skills/archsig-diff-check/SKILL.md)
- **Design Law-driven QA tests, find blind spots, and plan PR/TLC regressions**: [archsig-test-design](skills/archsig-test-design/SKILL.md)
- **Explore repairs, design options, or staged migrations**: [archsig-design-explore](skills/archsig-design-explore/SKILL.md)
- **Visualize how code implements Laws in a standalone HTML (Layer 1 code + Layer 2+ geometry)**: [archsig-visualize](skills/archsig-visualize/SKILL.md)
- **All-in-one (cross-cutting tasks, large modeling, TLA+, all 16 commands)**: [archsig-observe](skills/archsig-observe/SKILL.md)

See [Manual Chapter 3 (Bundled SKILLs)](manual/en/03-bundled-skill.md).

### First Steps with the CLI (Verifying and Repairing a Business Invariant)

Try verifying and repairing a **billing invariant (`subtotal - discount == total` and `total >= 0`)** on a TypeScript file in a temporary directory:

```bash
mkdir -p /tmp/archsig-billing-demo/src
cd /tmp/archsig-billing-demo

cat <<'EOF' > src/billing.ts
// Business invariant: subtotal - discount == total and total >= 0
export function buildInvoice() {
  return { subtotal: 1000, discount: 300, total: 800 };
}
EOF

# Initialize workspace skeleton
archsig init --name BillingDemo --root .
```

Define the schema (`schemas/billing.atoms`), the Law (`laws/billing.law`), an empty ArchMap (`maps/billing.archmap`), and register them in `archsig.workspace`:

```bash
cat <<'EOF' > schemas/billing.atoms
schema Billing version 1 {
  entity Invoice "invoice" {
    subtotal: Q "gross amount";
    discount: Q "discount";
    total: Q "net total";
  }
}
EOF

cat <<'EOF' > laws/billing.law
law BillingRules using Billing {
  invariant required balanced(i: Invoice) {
    i.subtotal - i.discount == i.total and i.total >= 0
  }

  change adjust_discount(i: Invoice, dd: Q) {
    fix i.subtotal;
    fix i.total;
    allow i.discount = i.discount + dd;
  }
}
EOF

cat <<'EOF' > maps/billing.archmap
archmap BillingObs using Billing {
}
EOF

cat <<'EOF' > archsig.workspace
workspace BillingDemo {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
}
EOF
```

Check formatting, record the facts observed from `src/billing.ts:1-4` (which automatically updates `archsig.lock`), verify the business invariant, and search for a repair candidate:

```bash
archsig fmt --check

archsig record --map maps/billing.archmap --snapshot v1 \
  --origin llm_billing --mode observed --via llm_candidate --at src/billing.ts:1-4 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

archsig verify --snapshot v1 -H
archsig solve --change BillingRules.adjust_discount --snapshot v1 -H
```

For all 11 practical scenarios—including multi-PR merge checks (`archsig compose --merge`), conflict triage (`archsig triage`), TLA+ bridging (`archsig tla`), and layered-architecture modeling (`Ref`/`Owned`/`arrow`/`Set`/`Map`)—see [Practical Use Cases](manual/en/05-use-cases.md) and the bundled asset verification script.

## Using the Results

Every command returns a deterministic single-line JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`) on `stdout` by default. Pass `-H` / `--human` for a terminal summary or `--format pretty` for indented JSON.

1. **Read the verdict and exit code**:
   - `established` (`0`): The Law holds or feasible candidates were found.
   - `refuted` (`1`): A Law violation, conflict, or unsatisfiable condition was found.
   - `undetermined` (`2`): Required observations are missing or outside the solver's applicability bounds.
   - Other exit codes report input/runtime status: `usage` (`64`), `invalid` (`65`), `unsupported` (`69`), `error` (`70`), and `interrupted` (`124` timeout / `130` SIGINT / `143` SIGTERM).
2. **Inspect the evidence and source location**:
   In the example above, `archsig verify --snapshot v1 -H` exits with `1` (`[REFUTED]`) and reports `BillingRules.balanced` violated at `src/billing.ts:1-4`. Detailed audit artifacts are saved to `.archsig/evidence/<handle>.json` and can be inspected with:
   ```bash
   archsig show <handle> --evidence
   archsig explain <handle> -H
   ```
3. **Evaluate repair candidates and re-observe after editing code**:
   `archsig solve --change BillingRules.adjust_discount --snapshot v1 -H` exits with `0` (`[ESTABLISHED]`), issues a typed result handle (`h_sol_...`), and computes the repair candidate (`dd = -100`, i.e., `discount = 200`) that restores `BillingRules.balanced` while keeping `subtotal` and `total` fixed.
   - Re-verify a candidate against the Law before editing code:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - Apply the chosen fix to `src/billing.ts`, record the updated observation as a new snapshot (`v2`), and confirm the violation is resolved:
     ```bash
     archsig record --map maps/billing.archmap --snapshot v2 \
       --origin llm_billing_v2 --mode observed --via llm_candidate --at src/billing.ts:1-4 \
       --subject inv1:Invoice --set subtotal=1000 --set discount=200 --set total=800

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` reports `invariant_fixed` for `BillingRules.balanced`.

## Documentation

### Positioning & Background

- [Why ArchSig?](WHY_ARCHSIG.md) ([なぜ ArchSig か？](WHY_ARCHSIG.jp.md)) — How ArchSig and the SHIGURE engine differ from static analysis, formal methods, and Lean theorem proving, and how they work together

### User Manual (English)

- [English Manual Overview](manual/en/README.md) ([日本語マニュアル](manual/ja/README.md))
- [Chapter 1: Overview & Core Concepts](manual/en/01-overview.md)
- [Chapter 2: Quickstart](manual/en/02-quickstart.md)
- [Chapter 3: Using the Bundled SKILLs](manual/en/03-bundled-skill.md)
- [Chapter 4: Inputs, Outputs & How to Read Results](manual/en/04-inputs-and-outputs.md)
- [Chapter 5: Practical Use Cases (11 Workflows)](manual/en/05-use-cases.md)
- [Chapter 6: CLI Command Reference (All 16 Commands)](manual/en/06-cli-and-queries.md)
- [Chapter 7: Troubleshooting, Boundaries & Glossary](manual/en/07-troubleshooting.md)

### Bundled SKILLs

- [archsig-spec-check](skills/archsig-spec-check/SKILL.md) — Spec / PRD / coding-rule compliance check
- [archsig-diff-check](skills/archsig-diff-check/SKILL.md) — PR / local diff compliance and impact check (existing workspace required)
- [archsig-test-design](skills/archsig-test-design/SKILL.md) — Law-driven QA test specification derivation, coverage diagnostics, and PR/TLC regression planning
- [archsig-design-explore](skills/archsig-design-explore/SKILL.md) — Repair, design alternative, and staged migration exploration
- [archsig-visualize](skills/archsig-visualize/SKILL.md) — Interactive standalone HTML pairing Layer 1 code structure with Layer 2+ architectural geometry
- [archsig-observe](skills/archsig-observe/SKILL.md) — All-in-one integrated SKILL (all 16 commands, TLA+ bridge, large modeling)
- [archsig-help](skills/archsig-help/SKILL.md) — Read-only advisor for SKILL selection, DSL/CLI usage, and troubleshooting
- Shared foundation: `skills/_shared/` (shared references, `verify-assets.sh`, and Unified DSL assets for UC-1..UC-10 and negatives; no Python or `jq` required)

## Compatibility

I/O compatibility (Unified DSL, CLI commands, and the `archsig.response/1` output format) is preserved across the **v0.6.x** series. Compatibility is not guaranteed for **v0.7.x** and later.
