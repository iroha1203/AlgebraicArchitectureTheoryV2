---
layout: archsig.njk
lang: en
navSection: quickstart
docsLayout: true
title: "Quick Start — ArchSig v0.6.0"
heading: "Quick Start (First 15 Minutes)"
eyebrow: "PRODUCT // QUICK START"
description: "Verify the ArchSig v0.6.0 binary, run the 31-case smoke test, and complete the full billing invariant cycle from init to verify, solve, explain, and diff."
order: 203
llmsLabel: "ArchSig Quick Start (EN)"
---

Get ArchSig {{ site.archsigVersion }} running in 15 minutes: verify the standalone Rust binary, run the bundled 31-case smoke test, and walk through a complete `init` → `record` → `verify` → `solve` → `verify --on` → `diff` cycle on a billing invariant.

## 0. Get the Binary

Download the prebuilt release archive from [GitHub Releases ({{ site.archsigVersion }})]({{ site.archsigReleaseUrl }}), or build from source with a Rust 2024 edition toolchain:

```sh
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig/target/release:$PATH"
archsig version
```

(Omit `--release` for a debug build under `tools/archsig/target/debug`.)

## 1. Verify the Bundle and Run Smoke Tests

If you extracted a release archive to `$bundle`, verify the standalone CLI binary version first:

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

`stdout` emits a single-line deterministic JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`, `"version": "0.6.0"`).

To verify all bundled UC-1..UC-10 and negative assets against the binary in an isolated directory (pure POSIX `sh`, no Python or `jq` required):

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

Seeing `ALL CHECKS PASSED (31 cases)` confirms the binary, assets, and SKILL links work end-to-end.

## 2. Recommended Path: Start with an AI Agent + Bundled SKILLs

When analyzing a real repository, install `skills/_shared/` alongside the bundled SKILL directories into your AI coding agent and pick the SKILL matching your task:

- **Not sure which SKILL or command to use?**: `$archsig-help` (read-only advisor)
- **Audit code against specs, PRDs, or coding rules**: `$archsig-spec-check`
- **Check a PR or local diff against an existing workspace**: `$archsig-diff-check`
- **Explore repairs, design options, or staged migrations**: `$archsig-design-explore`
- **Visualize code structure (Layer 1) + Law geometry (Layer 2+) in HTML**: `$archsig-visualize`
- **Cross-cutting tasks, large initial modeling, TLA+ bridge, or all 16 commands**: `$archsig-observe`

Provide the target repository root (`--root`), the `cli` binary path, and a separate writable `$work` directory. The SKILL guides the agent through Unified DSL authoring, provenance-safe `archsig record`, handle chaining, and pausing at the four explicit human decision gates (see [6 Bundled SKILLs](../skills/)).

## 3. Minimal Direct CLI Walkthrough (Unified DSL)

Run a complete cycle—initialize a workspace, record an observation, verify rules, solve repairs, inspect evidence, and re-verify a synthesized candidate handle—in an isolated directory:

```sh
mkdir -p /tmp/demo-archsig/src
cd /tmp/demo-archsig
cat <<'EOF' > src/billing.rs
pub fn calc() -> i64 { 800 }
EOF

# 1. Initialize workspace skeleton (schemas/, laws/, maps/, archsig.workspace)
"$cli" init --name BillingDemo --root .
```

Create a minimal schema (`schemas/billing.atoms`), law (`laws/billing.law`), and empty archmap (`maps/billing.archmap`), then register them in `archsig.workspace`:

```sh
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

Now run the formatting check, record an observation (which automatically populates `archsig.lock`), verify, solve, inspect, and verify the returned candidate handle:

```sh
# 2. Check formatting and record initial observation (updates archsig.lock)
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

# 3. Verify rules (exit 1: refuted because 1000 - 300 != 800)
"$cli" verify --snapshot v1 -H

# 4. Search repair candidates (exit 0: established, emits handle h_sol_...)
"$cli" solve --change BillingRules.adjust_discount --snapshot v1

# 5. Inspect evidence and verify the candidate handle before editing code
"$cli" explain h_sol_XXXXXX -H
"$cli" verify --on h_sol_XXXXXX#0 -H    # exit 0 (established on repaired candidate)

# 6. After applying the fix to src/billing.rs (discount = 200), record v2 and diff
"$cli" record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set discount=200
"$cli" verify --snapshot v2 -H          # exit 0 (established)
"$cli" diff v1 v2 -H                    # confirms invariant_fixed
```

Replace `h_sol_XXXXXX` with the actual handle returned by `archsig solve`.

## 4. Output Formats and Exit Codes

Every command emits deterministic single-line JSON (`archsig.response/1`) on `stdout` by default:

- `--format json` (default): deterministic single-line JSON for scripts and AI agents.
- `--format pretty`: indented JSON for human inspection.
- `-H` / `--human`: concise terminal summary with 1-based source locations.

| Verdict / Status | Exit Code | Meaning |
| --- | --- | --- |
| `established` | `0` | Law holds or feasible repair candidates were found. |
| `refuted` | `1` | Concrete Law violation, conflict, or unsatisfiable condition found. |
| `undetermined` | `2` | Required observations are missing or outside solver applicability bounds. |
| `usage` / `invalid` / `unsupported` / `error` | `64` / `65` / `69` / `70` | CLI flag error, DSL syntax/type error, unsupported construct, or runtime error. |
| `interrupted` | `124` / `130` / `143` | Timeout, SIGINT, or SIGTERM. |

## Where to Go Next

- [6 Bundled SKILLs](../skills/) — Install the SKILLs into Codex, Claude Code, or your AI agent and explore `archsig-visualize`
- [Architecture: Unified DSL & SHIGURE Engine](../architecture/) — Understand the three-layer design and 7 Law primitives
- [Practical Use Cases](../docs/use-cases/) — Multi-PR merge checks (`compose --merge`), conflict triage (`triage`), and TLA+ bridging (`tla`)
- [CLI Command Reference](../docs/cli/) — Complete reference for all 16 commands
