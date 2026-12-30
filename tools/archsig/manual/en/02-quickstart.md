# Chapter 2: Quickstart

[<- Chapter 1: Overview](01-overview.md) | [Back to Contents](README.md) | [Next: Bundled SKILL ->](03-bundled-skill.md)

## 1. Verify the Bundle and Run Smoke Tests

Check the standalone CLI binary version first:

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

`stdout` emits a single-line deterministic JSON envelope (`archsig.response/1`, `semantics: "archsig/0.6.0"`, `"version": "0.6.1"`).

To verify all bundled UC-1..UC-12, `profile-production-hardening`, and negative assets against the binary in an isolated directory (pure POSIX `sh`, no Python required):

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

Seeing `ALL CHECKS PASSED (37 cases)` confirms the binary, assets, and SKILL links work end-to-end. UC-1..UC-10 cover everyday specification checks, dependency architecture, diff impact, conflict triage, staged migration, and TLA+ bridging, while `uc11-coupled-borromean-repair` (coupled non-regression repair, 3-branch higher-order PR merging, and integer impossibility proofs), `uc12-cross-domain-hardening` (Terraform + Kubernetes + TypeScript hardening and diff-scoped QA compression), and `profile-production-hardening` (`verify --include-optional` blocking vs advisory hardening checks) demonstrate advanced production workflows.

## 2. Recommended Path: Start with an AI Agent + Bundled SKILLs

When analyzing a real repository, install `skills/_shared/` alongside the bundled SKILL directories into your AI coding agent and pick the SKILL matching your task:

- **Not sure which SKILL or command to use?**: `$archsig-help` (read-only advisor)
- **Audit code against specs, PRDs, or production hardening profiles**: `$archsig-spec-check`
- **Check a PR or local diff for impact, regressions, and concurrent merges**: `$archsig-diff-check`
- **Derive Law-driven QA test specs, find blind spots, and plan PR/TLC regressions**: `$archsig-test-design`
- **Explore zero-regression repairs, design options, future resilience, or staged migrations**: `$archsig-design-explore`
- **Visualize code structure (Layer 1) + Law geometry (Layer 2+) in HTML**: `$archsig-visualize`
- **Cross-cutting tasks, large initial modeling, TLA+ bridge, or all 16 commands**: `$archsig-observe`

Provide the target repository root (`--root`), the `cli` binary path, and a separate writable `$work` directory. The SKILL guides the agent through Unified DSL authoring, provenance-safe `archsig record`, handle chaining, and pausing at the four explicit human decision gates (see [Chapter 3](03-bundled-skill.md) for basic-to-advanced prompt templates).

## 3. Minimal Direct CLI Walkthrough (From Basic `verify`/`diff` to Coupled Repair)

This single walkthrough takes you from everyday basics (`init`, `record`, `verify`, `diff`) into non-regression repair (`--why-not`, `solve`, `verify --on`) on the same workspace. Using a cross-service timeout policy spanning API gateway, auth, and database layers with **three coupled invariants (`gateway_ms - auth_ms - db_ms == overhead_ms`, `auth_ms <= 200`, and `50 <= db_ms <= 60`)**, you detect the violations, block a naive local fix *before* coding with `--why-not`, synthesize a zero-regression joint repair, and verify the post-edit diff:

```sh
mkdir -p /tmp/demo-archsig/src
cd /tmp/demo-archsig
cat <<'EOF' > src/gateway_timeouts.ts
// 3 coupled invariants: gateway_ms - auth_ms - db_ms == overhead_ms, auth_ms <= 200, 50 <= db_ms <= 60
export const TIMEOUTS = { gatewayMs: 1000, authMs: 180, dbMs: 40, overheadMs: 750 };
EOF

# 1. Initialize workspace skeleton (schemas/, laws/, maps/, archsig.workspace)
"$cli" init --name TimeoutDemo --root .
```

Create the schema (`schemas/topology.atoms`), Law (`laws/topology.law`), and empty ArchMap (`maps/topology.archmap`), then register them in `archsig.workspace`:

```sh
cat <<'EOF' > schemas/topology.atoms
schema ServiceTopology version 1 {
  entity TimeoutChain "cross-service request timeout budget" {
    gateway_ms: Q "API gateway end-to-end deadline in ms";
    auth_ms: Q "auth service call timeout in ms";
    db_ms: Q "database query timeout in ms";
    overhead_ms: Q "gateway serialization and network overhead in ms";
  }
}
EOF

cat <<'EOF' > laws/topology.law
law TimeoutPolicy using ServiceTopology {
  invariant required deadline_budget(t: TimeoutChain) {
    t.gateway_ms - t.auth_ms - t.db_ms == t.overhead_ms
  }

  invariant required auth_sla_cap(t: TimeoutChain) {
    t.auth_ms <= 200
  }

  invariant required db_pool_band(t: TimeoutChain) {
    t.db_ms >= 50 and t.db_ms <= 60
  }

  change retune_timeouts(t: TimeoutChain, da: Q, dd: Q) {
    fix t.gateway_ms;
    fix t.overhead_ms;
    allow t.auth_ms = t.auth_ms + da cost 1;
    allow t.db_ms = t.db_ms + dd cost 2;
  }
}
EOF

cat <<'EOF' > maps/topology.archmap
archmap TopologyObs using ServiceTopology {
}
EOF

cat <<'EOF' > archsig.workspace
workspace TimeoutDemo {
  root ".";
  schemas ["schemas/topology.atoms"];
  laws ["laws/topology.law"];
  maps ["maps/topology.archmap"];
}
EOF
```

Now run formatting check, record an observation (which automatically populates `archsig.lock`), verify coupled violations, reject a naive fix with `--why-not`, synthesize a joint repair, and diff after editing:

```sh
"$cli" fmt --check
"$cli" record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set gateway_ms=1000 --set auth_ms=180 --set db_ms=40 --set overhead_ms=750

# 1. Detect coupled violations (exit 1: both deadline_budget and db_pool_band fail)
"$cli" verify --snapshot v1 -H

# 2. Block a naive local fix (extending auth_ms to 210ms alone) BEFORE editing code
#    -> exit 1: reports both auth_sla_cap violation and unresolved db_pool_band
"$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# 3. Synthesize joint zero-regression candidates (exit 0 + typed handle h_sol_...)
"$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H
"$cli" explain h_sol_XXXXXX -H          # inspect observed facts, scope, backends & re-evaluation
"$cli" verify --on h_sol_XXXXXX#0 -H    # exit 0 (established on repaired candidate)

# 4. After applying the fix to src/gateway_timeouts.ts (e.g., auth_ms = 200, db_ms = 50), record v2 and diff:
"$cli" record --map maps/topology.archmap --snapshot v2 --extends v1 \
  --origin sa_timeouts_v2 --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set auth_ms=200 --set db_ms=50
"$cli" verify --snapshot v2 -H          # exit 0 (established)
"$cli" diff v1 v2 -H                    # confirms both invariants fixed with zero regressions
```

Use `--format json` (default) for scripts/agents, `--format pretty` for indented JSON, or `-H` (`--human`) for structured terminal summaries. Continue to [Chapter 5 (Practical Use Cases)](05-use-cases.md) for all 13 scenarios spanning everyday basics (spec checks, layered dependencies, PR diffs, QA test design) through 3-branch higher-order PR merging, cross-domain hardening, staged rollouts, and TLA+ bridging.
