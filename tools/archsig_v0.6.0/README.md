# ArchSig v0.6.0

[日本語版はこちら](README.jp.md)

ArchSig lets you encode what you want to preserve in your software as Laws. It uses observations from source code to check whether the current implementation satisfies those Laws and to compute which changes are feasible.

For full walkthroughs, use cases, and command references, see the [English Manual](manual/en/README.md).

## What ArchSig Does

"What you want to preserve" includes business specifications (such as discount caps or balance invariants), coding rules, architectural design conventions (such as layer dependency rules), and interface compatibility.

For example, consider the design convention **"the domain layer must not directly depend on the infrastructure layer"**:

- **Encode in a Law**: Declare the invariant (`no_domain_to_infra`) and the permitted change (`redirect_target`) in the Unified DSL (`*.atoms`, `*.law`).
- **Observe from source code**: Record module dependency facts from implementation files (for example `src/order_service.rs:1-3`) along with their source locations and acquisition method (such as static analysis) into `*.archmap`.
- **Compute feasible changes**: Detect violations tied to exact source lines, and compute which target layers satisfy the Law within the permitted change scope.

Source code is the single source of truth for the current implementation. ArchSig computes results on the observed model; after applying a chosen change to your code, you re-observe and re-verify against the updated source.

ArchSig also connects with tools you already use:

- **Static analysis intake**: Import facts from existing compilers, type checkers, or linters into `*.archmap` with `static_analysis` provenance, and triage conflicts against specifications or LLM candidates (`archsig triage`).
- **TLA+ (TLC) round-trip integration**: Export guarded state transitions to TLA+ (`archsig tla export`) for bounded model checking with TLC, and ingest pass results or counterexample traces back into your workspace (`archsig tla ingest`).

## Getting Started

### Status and Compatibility

- **Release status**: ArchSig v0.6.0 is preparing for release once the remaining in-progress issues and QA checks finish; today you can build and run it directly from source.
- **Compatibility policy**: I/O compatibility (Unified DSL, CLI commands, and the `archsig.response/1` output format) is preserved across the **v0.6.x** series. Compatibility is not guaranteed for **v0.7.x** and later.

### Build from Source

Run from the repository root with a Rust toolchain that supports Rust 2024 edition:

```bash
cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig_v0.6.0/target/release:$PATH"
archsig version
```

(Omit `--release` for a debug build under `tools/archsig_v0.6.0/target/debug`.)

### Recommended: Start with the Bundled SKILL (`archsig-observe`)

For real repositories, the fastest path is to load the bundled [archsig-observe SKILL](skills/archsig-observe/SKILL.md) into your AI coding agent and describe your repository path and the rules you want to preserve. The SKILL guides the agent through creating workspace files, recording provenance-backed observations, running verification and repair search, and pausing for human decisions only when needed. See [Manual Chapter 3 (Bundled SKILL)](manual/en/03-bundled-skill.md).

### First Steps with the CLI

Try the layer dependency convention end-to-end in a temporary directory:

```bash
mkdir -p /tmp/archsig-layer-demo/src
cd /tmp/archsig-layer-demo

cat <<'EOF' > src/order_service.rs
use crate::infra::db_client::DbClient;

pub fn place_order(db: &DbClient) {}
EOF

# 1. Initialize workspace skeleton
archsig init --name LayerDemo --root .
```

Define the schema (`schemas/layers.atoms`), the Law (`laws/layers.law`), an empty ArchMap (`maps/layers.archmap`), and register them in `archsig.workspace`:

```bash
cat <<'EOF' > schemas/layers.atoms
schema Layering version 1 {
  data Layer "architectural layer" {
    Domain "domain layer";
    Application "application layer";
    Infra "infrastructure layer";
  }

  entity Dependency "module dependency edge" {
    from_layer: Layer "source module layer";
    to_layer: Layer "target module layer";
  }
}
EOF

cat <<'EOF' > laws/layers.law
law LayerRules using Layering {
  invariant required no_domain_to_infra(d: Dependency) when d.from_layer == Layer.Domain {
    d.to_layer != Layer.Infra
  }

  change redirect_target(d: Dependency, next_layer: Layer) {
    fix d.from_layer;
    allow d.to_layer = next_layer;
  }
}
EOF

cat <<'EOF' > maps/layers.archmap
archmap LayerObs using Layering {
}
EOF

cat <<'EOF' > archsig.workspace
workspace LayerDemo {
  root ".";
  schemas ["schemas/layers.atoms"];
  laws ["laws/layers.law"];
  maps ["maps/layers.archmap"];
}
EOF
```

Check formatting, record an observation from `src/order_service.rs:1-3` (which automatically updates `archsig.lock`), verify the rule, and search for feasible changes:

```bash
archsig fmt --check

archsig record --map maps/layers.archmap --snapshot v1 \
  --origin sa_deps --mode observed --via static_analysis --at src/order_service.rs:1-3 \
  --subject dep_order_db:Dependency --set from_layer=Layer.Domain --set to_layer=Layer.Infra

archsig verify --snapshot v1 -H
archsig solve --change LayerRules.redirect_target --snapshot v1 -H
```

## Using the Results

Every command returns a deterministic single-line JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`) on `stdout` by default. Pass `-H` / `--human` for a terminal summary or `--format pretty` for indented JSON.

1. **Read the verdict and exit code**:
   - `established` (`0`): The rule holds or feasible candidates were found.
   - `refuted` (`1`): A violation or unsatisfiable condition was found.
   - `undetermined` (`2`): Required observations are missing or outside the solver's applicability bounds (never silently approximated).
   - Other exit codes report input/runtime status: `usage` (`64`), `invalid` (`65`), `unsupported` (`69`), `error` (`70`), and `interrupted` (`124` timeout / `130` SIGINT / `143` SIGTERM).
2. **Inspect the evidence and source location**:
   In the example above, `archsig verify --snapshot v1 -H` exits with `1` (`[REFUTED]`) and reports `LayerRules.no_domain_to_infra` violated at `src/order_service.rs:1-3`. Detailed proof artifacts are saved to `.archsig/evidence/<handle>.json` and can be inspected with:
   ```bash
   archsig show <handle> --evidence
   ```
3. **Evaluate repair candidates and re-observe after editing code**:
   `archsig solve --change LayerRules.redirect_target --snapshot v1 -H` exits with `0` (`[ESTABLISHED]`), issues a typed result handle (`h_sol_...`), and lists two feasible repair candidates (`#0: to_layer=Layering.Layer.Domain`, `#1: to_layer=Layering.Layer.Application`) together with a `next_actions` prompt to choose between them.
   - Re-verify a candidate on the model before editing code:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - Apply the chosen design change to `src/order_service.rs`, record the updated observation as a new snapshot (`v2`), and confirm the violation is resolved:
     ```bash
     archsig record --map maps/layers.archmap --snapshot v2 \
       --origin sa_deps_v2 --mode observed --via static_analysis --at src/order_service.rs:1-3 \
       --subject dep_order_db:Dependency --set from_layer=Layer.Domain --set to_layer=Layer.Domain

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` reports `invariant_fixed` for `LayerRules.no_domain_to_infra`.

## Documentation

### User Manual (English)

- [English Manual Overview](manual/en/README.md) ([日本語マニュアル](manual/ja/README.md))
- [Chapter 1: Overview & Core Concepts](manual/en/01-overview.md)
- [Chapter 2: Quickstart](manual/en/02-quickstart.md)
- [Chapter 3: Using the Bundled SKILL (`archsig-observe`)](manual/en/03-bundled-skill.md)
- [Chapter 4: Inputs, Outputs & How to Read Results](manual/en/04-inputs-and-outputs.md)
- [Chapter 5: Practical Use Cases (9 Workflows)](manual/en/05-use-cases.md)
- [Chapter 6: CLI Command Reference (All 15 Commands)](manual/en/06-cli-and-queries.md)
- [Chapter 7: Troubleshooting, Boundaries & Glossary](manual/en/07-troubleshooting.md)

### Bundled SKILL

- [Bundled `archsig-observe` SKILL](skills/archsig-observe/SKILL.md) (references, `verify-assets.sh`, and Unified DSL assets for UC-1..UC-9 and negatives; no Python or `jq` required)
