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

To verify all bundled UC-1..UC-9 and negative assets against the binary in an isolated directory (pure POSIX `sh`, no Python required):

```sh
sh "$bundle/skills/archsig-observe/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

Seeing `ALL CHECKS PASSED (25 cases)` confirms the binary and assets work end-to-end.

## 2. Recommended Path: Start with an AI Agent + Bundled SKILL

When analyzing an unfamiliar repository, load `skills/archsig-observe/SKILL.md` (`$archsig-observe`) into your coding agent, provide the target repo root, the `cli` binary path, and a separate writable `$work` directory. The SKILL guides the agent through creating Unified DSL files, recording provenance cleanly via `archsig record`, chaining `handle`s, and pausing only at the four explicit human decision gates.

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
    allow i.discount = i.discount + dd;
    allow i.total = i.total - dd;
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
"$cli" verify --on h_sol_XXXXXX#0 -H    # exit 0 (established on repaired candidate)
```

Use `--format json` (default) for scripts/agents, `--format pretty` for indented JSON, or `-H` (`--human`) for structured terminal summaries.
