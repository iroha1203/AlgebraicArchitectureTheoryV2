# Common Loop, Bootstrap Scale, and Multi-Owner Assembly

See [Core Rules](core-rules.md) for the single source of truth on binary resolution, layer boundaries, and the 4-stage freshness recovery guardrail.

## 1. Post-`init` Bootstrap & Scale-Based Observation

`archsig init --name App --root "$repo" --dir "$work/ws"` writes an empty `archsig.workspace` (`schemas []; laws []; maps [];`) and creates `schemas/`, `laws/`, and `maps/`. Always populate and register initial files before running `record` or compute commands:

```sh
# After init, create schemas/app.atoms, laws/app.law, maps/app.archmap and list them in archsig.workspace.
# A) Bulk initial capture (50–100+ subjects / static-analyzer output):
"$cli" record --workspace "$work/ws/archsig.workspace" --map maps/app.archmap --snapshot v1 --batch - < facts.jsonl
"$cli" fmt --workspace "$work/ws/archsig.workspace"
"$cli" lock --workspace "$work/ws/archsig.workspace"
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness

# B) Incremental update / post-fix snapshot (uses `--extends` and reuses existing origin):
"$cli" record --workspace "$work/ws/archsig.workspace" \
  --map maps/app.archmap --snapshot v2 --extends v1 \
  --origin sa_core --at src/app.rs:15-22 --set item1.limit=100
"$cli" diff --workspace "$work/ws/archsig.workspace" v1 v2
```

- When `--snapshot` is omitted, compute commands resolve `default_snapshot` or a unique maximal snapshot in the `extends` DAG.
- Use `plan-obs --from <verify_handle>` when `verify` stops with `unobserved_dependency` (exit `2`), and `show <handle>#0 --evidence` + `verify --on <handle>#0` before editing real source.

## 2. Multi-Owner Composition (`archsig compose`)

`archsig compose` handles 6 mutually exclusive team/multi-change workflows:

```sh
# 1. Assemble partitioned team snapshots via correspondence
"$cli" compose --assemble \
  --correspondence OrgRules.link_map,OrgRules.billing_link \
  --snapshots v_order,v_inv,v_billing \
  --join o1.id==i1.oid

# 2. Compute minimal additional public reads if assembly hits visibility_insufficient (exit 2)
"$cli" compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv --snapshot v_inv

# 3. Merge 2 or 3+ concurrent PR repair handles (checks commutativity / overlap)
"$cli" compose --merge h_sol_a#0 h_sol_b#0 h_sol_c#0 --correspondence OrgRules.link_map

# 4. Verify boundary-preserving internal law replacement
"$cli" compose --internal-replace --expose Boundary.pub_api --before-law BeforeLaw --after-law AfterLaw --snapshot v1

# 5. Plan bounded staged migration (concurrent width, bridges, optimal path)
"$cli" compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 4 --snapshots v_inv

# 6. Compare coarse vs fine rule formulations
"$cli" compose --compare-reading --coarse CoarseLaw --fine FineLaw --correspondence OrgRules.link_map --snapshot v1
```
