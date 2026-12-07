# Static Analysis Intake and Conflict Triage

## 1. Separating Static Analysis Tools from LLM Readings

Strictly separate `Origin` acquisition methods depending on whether an existing static analyzer (type checker, linter, compiler for Rust / Go / TypeScript / Python / Java / C#, etc.) was **actually executed** versus direct source reading by an AI agent:

| Source | `Origin.mode` | `Origin.kind` (`via`) | Rule |
| --- | --- | --- | --- |
| Deterministic output from an executed tool (type checker, AST, constant analyzer) | `observed` | `static_analysis` | Use only for facts produced by an actual tool run |
| Runtime observations from tests or traces | `proposed` | `runtime_observation` | Do not mix directly into `observed` implementation facts |
| Direct source reading or hypothesis by an AI agent | `observed` / `proposed` | `llm_candidate` | Record unconfirmed conflicting readings with `--candidate --mode proposed` |
| Specification rule or human-confirmed finding | `specification` / `observed` | `human_adopted` | Never assign without explicit human confirmation |

- When no static analyzer is available, ArchSig still completes the entire workflow using `via llm_candidate`. Never attach `--via static_analysis` without running a tool.

---

## 2. Preventing Conclusion Injection

When importing tool or LLM findings, never place diagnostic verdicts, conclusion flags, or solver outputs as identifiers in `.atoms` or `.archmap` (`conclusion_injection`, exit `65`).

- Forbidden identifier examples: `is_violation`, `has_mismatch`, `is_repairable`, `residual_ideal`, `empty_witness`, `obstruction`, `syzygy`, `cohomology`, `cech_defect`, `invalidation_cone`, `minimal_conflict_sets`, `minimal_supports`, `law_holds`, `verdict`, `proof_scope`.
- Even if the codebase has an existing status/check flag, define Atoms for the raw input states, config values, and constrained parameters rather than conclusion flags.

---

## 3. Recording Conflicting Candidates and Running Triage (`record --candidate` -> `triage`)

When a static analyzer and an LLM reading (or specification) disagree on a slot, do not overwrite either value. Keep both via `archsig record --candidate` and prioritize checks with `archsig triage`.

Configure confirmation costs in the Law (`observe_cost` in `expose` / `change` / `view`), never in `.archmap` (default cost is `1`).

```sh
# 1. Record a conflicting LLM candidate
archsig record --map maps/cfg.archmap --snapshot v1 \
  --candidate --origin o_llm --mode proposed --via llm_candidate \
  --at src/cfg.rs:2-2 --note "wrapper cap interpretation" \
  --set o1.discount=10

# 2. Run multi-source conflict triage (add -H for readable summary)
archsig triage --snapshot v1
```

Structured output includes:
- **`verdict: "refuted"` (exit `1`)**: direct contradiction between sources or violation of target Laws (`established`, exit `0`, if all candidates are consistent).
- **`findings[]`**: minimal conflict sets (MUS), confirmation priority (`high_llm_candidate` -> `medium_conflict` -> `low_unverified`), and 1-based source `locations[]` when `--root` is active.
- **`candidates[]`**: minimal support sets (`minimal_support`) and lowest-cost confirmation candidates that satisfy the target Laws.
- **`next_actions[]`**: prompts the `confirm_observation` human decision gate.

---

## 4. Recording Confirmed Facts and Comparing Before/After (`diff v1 v2`)

Once a human inspects the cited lines (starting with `high_llm_candidate`) and confirms the true value, either remove the rejected candidate or record the confirmed value in a new snapshot `v2 extends v1` (which automatically resolves inherited candidates on updated fields).

```sh
# Remove a rejected candidate
archsig record --map maps/cfg.archmap --snapshot v1 --origin o_sa --remove candidate o1.discount

# Record the confirmed value in a new snapshot and compare
archsig record --map maps/cfg.archmap --snapshot v2 --extends v1 --origin o_sa --set o1.discount=10
archsig diff v1 v2 --target CfgRules.balance_ok
```
