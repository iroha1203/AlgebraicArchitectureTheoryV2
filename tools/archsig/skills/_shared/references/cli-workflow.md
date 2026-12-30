# ArchSig v0.6.1 CLI Workflow

For layer separation, provenance discipline, and freshness recovery rules, see [Core Rules](core-rules.md).

## 1. All 16 CLI Commands

Every option accepts both `--flag value` and `--flag=value`. Unknown flags or conflicting options return `usage` (exit `64`).

| Category | Command | Purpose and Key Syntax |
| --- | --- | --- |
| Maintenance | `init` | Initialize empty `archsig.workspace` (`schemas []; laws []; maps [];`) and `schemas/`, `laws/`, `maps/` (validates `--name` as `UpperIdent` before FS writes): `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Maintenance | `fmt` | Canonical Unified DSL formatting/check (`.workspace`/`.atoms`/`.law`/`.archmap`/`.lock`): `archsig fmt [--check] [PATHS...]` |
| Maintenance | `lock` | Verify or update `archsig.lock` (stops safely on anchor drift): `archsig lock [--check \| --relocate \| --rehash [--anchor "rel/path:L1-L2"]]` |
| Maintenance | `record` | Atomically update `.archmap` and `archsig.lock` under `.archsig/write.lock` (single fact, bulk `--batch <FILE\|->` JSON/JSONL, verified handle materialization `--on HANDLE[#IDX]` as `proposed`, or human triage adoption `--adopt TRIAGE_HANDLE[#IDX]` as `observed via human_adopted`; disallowed under `--locked`): `archsig record [--map PATH] (--batch <FILE\|-> \| --on HANDLE[#IDX] --snapshot ID \| --adopt TRIAGE_HANDLE[#IDX] --snapshot ID [--extends ID] [--origin ID] \| --origin ID [--mode M --via K] [--at path:L1-L2] [--note TEXT] (--snapshot ID [--extends ID] (--subject ID:TypeRef [--owned-by ID] --set K=V ... \| --candidate [--alias A==B] \| --complete TypeRef [--where FIELD==SUBJ] \| --remove KIND TARGET) \| --interpretation ID --on SNAP --branch ID ... \| --trace ID --on TypeRef[,@s] --observing TypeExpr --entry ...))` |
| Maintenance | `status` | Static validation, IR digest, complete declaration list, missing slots, and lock freshness report: `archsig status [--freshness]` |
| Compute | `verify` | Check rules (default enumerates up to 50 violations per invariant; `--include-optional` audits `invariant optional` as non-blocking warnings), evaluate `view`s, partial evaluation, single-pass incremental re-verification (`--from-diff`), all-words safety (`--op` filter, membership certificate), or closed-scope infeasibility: `archsig verify [--snapshot ID] [--law-module M] [--target DECL]... [--bind P=@snap/subj] [--include-optional] [--max-violations N \| --all-violations] [--eval VIEW \| --on HANDLE \| --from-diff H_DIF [--baseline H_VER] \| --all-words [--entity E] [--op OP]... [--param-val K=V] [--dual-probe] \| --closed-scope --expose E... [--change C]]` |
| Compute | `solve` | Search repair candidates (including bounded int difference inequalities, `Q` strict inequalities, `Q`/`Fp` `!=` -> `invertible`, structural reuse `--from`, realization handle `--on`, multi-subject independent repair `--each-violating`, minimal-delta ranking), Pareto optimization, diagnosis (including multi-source consensus & min prime), future-requirement resilience, why-not assignment check: `archsig solve (--change DECL \| --from HANDLE [--allow-scope SLOTS \| --freeze SLOTS \| --change DECL]) [--snapshot ID \| --on HANDLE] [--law-module M] [--target DECL]... [--bind ...] [--each-violating] [--diagnose] [--optimize scope,cost] [--future-req DECL [--req-dir K=V] [--compare-law LAW]] [--req-dir K=V] [--rational-relax] [--max-candidates N] [--why-not S.F=V[,...]]` |
| Compute | `compose` | 6 mutually exclusive modes: `archsig compose (--assemble \| --merge H... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading) ...` |
| Compute | `triage` | Multi-source conflict triage (including finite enums and finite `Text` candidates), multi-observer snapshot comparison (`--compare`), & contextual alias equivalence: `archsig triage ([--snapshot ID] \| --compare S1 S2 ... \| --aliases [--correspondence C] [--expose E] [--context-closed]) [--law-module M] [--target DECL]...` |
| Compute | `plan-obs` | Observation planning, goal comparison, adaptive narrowing, minimal realization & holdout prediction, operation-graph finite determination, Law-driven QA test design & coverage: `archsig plan-obs (--from H [--observe K=V]... \| --interpretation ID [--change C] [--goal detect\|decide\|repair\|identify] [--observe K=V]... [--adaptive] [--max-strata N] \| --from-trace ID [--max-state-dim N\|E=N]... [--predict W,...]... [--compare ID] [--check-minimality] \| --check-fibers --expose E... [--target T] [--goal G] \| --test-cases [--snapshot S \| --on H] [--law-module M] [--from-diff H \| --from-tla H] \| --coverage [--snapshot S] [--interpretation ID] [--expose E...] [--goal G] \| --op-graph [--snapshot S] [--expose E...] [--law-module M])` |
| Compute | `diff` | Impact extraction (`--impact`, supports `--changed -` stdin pipe and `--changed-diff PATH\|-` unified diff line hunks, classifying `unmodeled_changed_path`), revision diffing, or candidate vs snapshot comparison: `archsig diff (--impact [--changed PATH\|-]... [--changed-diff PATH\|-]... \| <SNAP1> <SNAP2> \| <SNAP1> --on HANDLE) [--target DECL]... [--snf-reuse]` |
| Inspect | `show` | Inspect saved handle, candidate `#IDX`, or evidence artifact: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspect | `explain` | Explain verdict grounds offline in English (observed facts, scope, expanded backends/certificates, `ir_sync` + `drifted` warning & rerun `next_actions`): `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]` (`-H` renders 4 sections) |
| Bridge | `tla` (`export` / `ingest`) | Export finite state subset (`match`/`let`/`rem`/`Option<T>`, multi-entity/multi-subject, `--op`, `--state-constraint`, `--eventually`/`--fairness`, `--from-mapping`, batch missing bounds, realization `--on`) to TLA+/`.cfg`/`tla-mapping.json` and ingest TLC logs (6 outcomes including `liveness_violated` & `bound_exceeded` + full `trace_steps[]` timeline): `archsig tla export --out DIR [--law-module MOD] [--snapshot S \| --on H] [--subject ID]... [--from-mapping PATH] [--module NAME] [--bound K=A..B]... [--param OP.ARG=A..B]... [--op OP]... [--state-constraint VIEW]... [--eventually VIEW [--fairness weak\|strong\|none]] [--check-deadlock [true\|false] \| --no-check-deadlock]` / `archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot S] [--record-entity E] [--record-subject ID]` |
| Info | `version` | Return version (`0.6.1`), format (`archsig.response/1`), and semantics (`archsig/0.6.0`): `archsig version` |
| Info | `help` | Return command usage (`[COMMAND \| tla export \| tla ingest]`): `archsig help [COMMAND]` |

## 2. Common Global Flags (20 Total)

Global flags are accepted anywhere on the CLI:

- **Workspace & inputs**: `--workspace PATH` (`./archsig.workspace`), `--root PATH` (`workspace.root`), `--schema PATH`, `--law PATH`, `--map PATH` (repeatable or comma-separated).
- **Freshness & cache**: `--locked` (mutually exclusive with `--no-root`; fails exit `65` on any anchor drift), `--no-root` (`source_freshness: "unchecked"`), `--no-cache`.
- **Output & atomic writes**: `-H` / `--human`, `--format json|pretty|human` (default `json`), `--full-evidence`, `--out DIR`, `--overwrite`, `--create-parents`, `--no-fsync`, `--verbose` / `--progress`.
- **Execution control**: `--limit KEY=N` (positive integer), `--timeout DURATION` (`500ms`, `30s`, `2m`, `1h`), `--jobs N` (byte-identical output to `N=1`), `--max-file-bytes N` (default 64 MiB).

## 3. Response Envelope (`archsig.response/1`) & Handles

Every command outputs a deterministic single-line JSON envelope (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`). Compute commands save `.archsig/store/<handle>.json` and `.archsig/evidence/<handle>.json`, allowing chaining via `show h#0`, `explain h#0`, `verify --on h#0`, `compose --merge h1#0 h2#0`, `diff s1 --on h#0`, `tla export --on h#0`, and `plan-obs --from h`. Handles become `stale_handle` (exit `65`) once inputs change.

## 4. Exit Code × Command Recovery Playbook

| Exit Code | `verdict` | Meaning & Recovery Action |
| ---: | --- | --- |
| `0` | `established` | Rules hold / feasible solutions / command succeeded. Check `proof_scope.bounded` (TLA+) and record post-edit code snapshots. |
| `1` | `refuted` | `verify`/`solve`: read 1-based `locations[]` and `empty_witness` -> relax constraints or fix code (on `goal_references_pre_state_of_allowed_slot`, prime post-state `x.f'` in `goal`/`invertible`; on `out_of_scope_subject_violations`, run the suggested `--bind` commands in `next_actions[]`).<br>`triage`: inspect `high_llm_candidate` MUS -> confirm and resolve in `v2 extends v1`.<br>`status`/`lock`/`fmt --check`: run `lock --relocate` for `line_shifted`, inspect `stale_content` -> `lock --rehash --anchor "..."`, or run `archsig fmt`. |
| `2` | `undetermined` | Valid non-claim output. Inspect `findings[].code`, `missing_slots[]`, and `next_actions[]` per Section 5. |
| `64` | `usage` | Fix CLI flag syntax, resolve `ambiguous_default_snapshot` (`--snapshot`), pass `--create-parents`/`--overwrite`, or drop conflicting flags (`--locked` + `--no-root`, `--rehash` vs `--relocate`, batch vs single-record flags). |
| `65` | `invalid` | Fix DSL syntax/type/reference errors, remove `conclusion_injection` identifiers, register files after `archsig init`, update drifted locks before `--locked`, or regenerate stale handles (`stale_handle`). |
| `69` | `unsupported` | Input uses constructs outside TLA+ exportable subset (`tla export`) or unsupported `tla-mapping` version; split subproblem or choose native ArchSig commands. |
| `70` | `error` | File I/O failure or `.archsig/write.lock` contention; check permissions and retry sequentially. |
| `124`/`130`/`143` | `interrupted` | Timeout (`--timeout`), `SIGINT`, or `SIGTERM`. Increase timeout, add `--jobs N`, or split snapshot components. |

(POSIX `141` `BrokenPipe` is returned only when `stdout`/`stderr` closes early.)

## 5. 26 `UndeterminedCode` Values Grouped Into 4 Recovery Categories

| Category | `UndeterminedCode` Values (`findings[].code`) | Recovery Playbook |
| --- | --- | --- |
| **A. Missing Observations, Empty Fiber, Visibility** | `unobserved_dependency`, `empty_interpretation_fiber`, `visibility_insufficient` | Run `plan-obs --from <handle>` -> observe cited `missing_slots[]` -> `archsig record`. For empty fibers (`vacuously_true_empty_fiber: true`), review inconsistent assumptions. For visibility gaps, run `compose --visibility` to compute minimal reads to `expose`. |
| **B. Model Check, Bounded Horizon, Resource Limits** | `guarded_operation_requires_model_check`, `unbounded_search_out_of_scope`, `resource_limit_exceeded`, `artin_order_out_of_scope` | Run `archsig tla export --law-module ... --bound ...` + TLC + `tla ingest` for `when`-guarded ops; add `max_steps` / `--max-steps` (or `max_length` inside `.law` `correspondence`); adjust the reported key with `--limit KEY=N` (e.g. `max_enum_points=512`) or isolate independent components. |
| **C. Algebraic / Coefficient Ring Out of Scope** | `nonlinear_point_existence_out_of_scope`, `integer_inequality_out_of_scope`, `rational_change_quantification`, `infinite_presentation_not_finitely_reducible`, `unsupported_coeff_ring`, `quotient_ideal_out_of_scope`, `open_condition_in_interaction`, `constructible_stratification_out_of_scope`, `finite_enumeration_out_of_scope`, `universal_ring_out_of_scope`, `non_noetherian_infinite_presentation`, `syzygy_out_of_scope`, `diagnostics_stratification_out_of_scope`, `unsupported_completion_class` | Reformulate using finite enumerations, linear rules, `--rational-relax` (for `Q` relaxation vs `Z`), or prime fields `Fp(p)`; split non-finitely-reducible subproblems and engage human gate `review_constraints_or_scope`. |
| **D. Graph / Operator Structural Preconditions** | `square_zero_condition_violated`, `disconnected_graph_out_of_scope`, `operator_not_uniquely_determined`, `operator_revision_reuse_rejected`, `applicability_condition_not_met` | Check square-zero ($M^2 = 0$) or graph connectivity assumptions, re-run without `--snf-reuse` on operator structure changes, or verify explicit applicability preconditions in `findings[].detail`. |

## 6. Tuning `--limit KEY=N`

When `resource_limit_exceeded` triggers, `next_actions[]` (`action: "adjust_limit"`) prints the exact `limit_name`, `current`, and `observed` threshold, plus a ready-to-run `--limit KEY=N` flag. Common keys: `max_enum_points` (`256`), `max_fp_points` (`65536`), `max_buchberger_pairs` (`4096`), `max_syzygy_pairs` (`4096`), `max_completions` (`4096`), `max_support_completions` (`4096`), `max_hitting_set_steps` (`50000`), `max_migration_states` (`1024`). Persist project-wide defaults with `limit KEY = N;` inside `archsig.workspace`.
