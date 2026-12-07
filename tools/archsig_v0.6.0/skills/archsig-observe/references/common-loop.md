# Common Loop and Multi-Owner Model Assembly

## 1. Standard Single-Workspace Iteration Loop

Chain typed handles from initial observation through repair selection, independent re-evaluation, and post-edit re-verification:

```sh
# 1. Check current observations, freshness, and missing slots
archsig status --freshness

# 2. Verify design rules (if slots are missing: exit 2 + missing_slots + handle)
archsig verify --snapshot v0

# 3. If slots are missing: identify minimal next observations, read source, and record
archsig plan-obs --from h_ver_XXXXXX
archsig record --map maps/billing.archmap --snapshot v0 --origin o_llm \
  --mode observed --via llm_candidate --at src/billing.rs:15-22 \
  --set inv1.discount=100

# 4. Search for repair candidates / parameter adjustments
archsig solve --change BillingRules.adjust_discount --snapshot v0

# 5. Inspect candidate evidence and independently re-verify against the original Law
archsig show h_sol_YYYYYY#0 --evidence
archsig verify --on h_sol_YYYYYY#0

# 6. After human review and real-code edits, record a new snapshot and diff
archsig record --map maps/billing.archmap --snapshot v1 --extends v0 \
  --origin sa_billing --mode observed --via static_analysis \
  --at src/billing.rs:15-22 --set inv1.discount=100
archsig diff v0 v1
```

---

## 2. Multi-Owner Assembly and Concurrent Composition (`archsig compose`)

Use `archsig compose` to assemble snapshots observed by multiple teams/services or merge concurrent PR change proposals in one command.

### 2.1 Assembling Partitioned Models (`compose --assemble`)

Combine two or more snapshots using `correspondence` declarations (and optional `--join` keys) and verify global Laws:

```sh
archsig compose --assemble \
  --correspondence OrgRules.link_map,OrgRules.billing_link \
  --snapshots v_order,v_inv,v_billing \
  --join o1.id==i1.oid
```

If exposed reads are insufficient for assembly, ArchSig returns `visibility_insufficient` (exit `2`); run `compose --visibility` to find minimal additional reads to expose.

### 2.2 Merging Concurrent PRs and Staged Migrations (`compose --merge` / `--migrate`)

```sh
# Merge 2 (or 3+) concurrent solve handles
archsig compose --merge h_sol_a#0 h_sol_b#0

# Plan staged migration (concurrent width, temporary bridges, state transitions, optimal path)
archsig compose --migrate OrgRules.rollout \
  --correspondence OrgRules.link_map \
  --max-steps 4 --snapshots v_inv
```

- Always bound staged migrations with `max_steps` in the Law or `--max-steps N` on the CLI (unbounded search returns `unbounded_search_out_of_scope`, exit `2`).
