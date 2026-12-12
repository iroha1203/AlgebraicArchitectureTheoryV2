# Chapter 2: Quickstart

[<- Chapter 1: Overview](01-overview.md) | [Back to Contents](README.md) | [Next: Bundled SKILL ->](03-bundled-skill.md)

## 1. Verify the Bundle and Run Smoke Tests

Check the standalone CLI binary version first:

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

`stdout` emits a single-line deterministic JSON envelope (`archsig.response/1`, `semantics: "archsig/0.6.0"`, `"version": "0.6.0"`).

To verify all bundled UC-1..UC-10 and negative assets against the binary in an isolated directory (pure POSIX `sh`, no Python required):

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

Provide the target repository root (`--root`), the `cli` binary path, and a separate writable `$work` directory. The SKILL guides the agent through Unified DSL authoring, provenance-safe `archsig record`, handle chaining, and pausing at the four explicit human decision gates (see [Chapter 3](03-bundled-skill.md)).

## 3. Minimal Direct CLI Walkthrough (Unified DSL)

Run a complete cycle—initialize workspace, record an observation, verify rules, solve repairs, and re-verify a synthesized candidate handle—in an isolated workspace:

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

Now run formatting check, record an observation (which automatically populates `archsig.lock`), verify, solve, and verify the returned candidate handle:

```sh
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

"$cli" verify --snapshot v1 -H          # exit 1 (refuted: 1000 - 300 != 800)
"$cli" solve --change BillingRules.adjust_discount --snapshot v1
"$cli" explain h_sol_XXXXXX -H          # inspect observed facts, scope, backends & re-evaluation
"$cli" verify --on h_sol_XXXXXX#0 -H    # exit 0 (established on repaired candidate)

# After applying the fix to src/billing.rs (e.g., discount = 200), record v2 and diff:
"$cli" record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set discount=200
"$cli" verify --snapshot v2 -H          # exit 0 (established)
"$cli" diff v1 v2 -H                    # confirms invariant_fixed
```

Use `--format json` (default) for scripts/agents, `--format pretty` for indented JSON, or `-H` (`--human`) for structured terminal summaries.
