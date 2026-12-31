# ArchSig 0.6.1 Core Rules and Shared Discipline

This document is the single source of truth shared by all bundled ArchSig 0.6.1 SKILLs (`archsig-observe`, `archsig-spec-check`, `archsig-diff-check`, `archsig-design-explore`, `archsig-test-design`, `archsig-visualize`, and `archsig-help`).

## 1. Binary Resolution and Workspace Separation

Anchor `skill` to the directory containing the active `SKILL.md`, keep `work` outside the target source tree (`--root`), and resolve `cli` in strictly three steps:

1. **Explicit path / env**: user-supplied path or `$ARCHSIG_BIN`
2. **Bundle-relative**: `"$skill/../../bin/archsig"` (or `"$bundle/bin/archsig"`; `.exe` on Windows)
3. **`$PATH` lookup**: `command -v archsig`

```sh
if [ -n "${ARCHSIG_BIN:-}" ] && [ -x "$ARCHSIG_BIN" ]; then
  cli=$ARCHSIG_BIN
elif [ -x "$skill/../../bin/archsig" ]; then
  cli="$skill/../../bin/archsig"
else
  cli=$(command -v archsig 2>/dev/null || true)
fi

[ -n "$cli" ] && "$cli" version
```

- Confirm `format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`, and `"version": "0.6.1"`.
- If the binary is missing or incompatible across all three steps, report it as unverified; never build the binary from source on your own.
- Keep verification scripts pure POSIX `sh`/`awk`/`grep` (no Python or `jq` dependency).

## 2. Layer Boundaries

Keep inputs strictly separated by layer:

| Layer | Put Here | Never Put Here |
| --- | --- | --- |
| **Schema (`*.atoms`)** | Code-independent vocabulary, types, doc strings, `owned by`, `align` | Observed values, verdicts, SHA-256 digests, conclusion identifiers |
| **Design Rules (`*.law`)** | The 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Hard-coded snapshot measurements, solver handles, raw matrices |
| **Observations (`*.archmap`)** | Facts with 1-based line anchors (`@ "rel/path:L1-L2"`), `mode`, `via`; `candidate`, `interpretation`, `trace` | Conclusion identifiers (`is_violation`, etc.), confirmation costs, SHA-256, byte offsets, test files |
| **Lock (`archsig.lock`)** | CLI-managed schema digest, file SHA-256, `byte_span`, excerpt digest | Manual edits or blind overwrites of drifted anchors |
| **Compute Engine (`archsig`)** | Unified IR, automatic backend selection & re-evaluation, typed handles, evidence JSON | Treating model checks (`exact_algebraic_model`) as runtime code proof; silent `missing` fill |

## 3. The 5 Non-Confusion Rules

1. **Separate `Origin.mode` (`observed`/`proposed`/`specification`) from `Origin.kind` (`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`)**: Use `via static_analysis` only for parsed AST/compiler/linter/type-checker outputs with exact source spans; use `via llm_candidate` for direct code reading or grep/regex searches (never label unexecuted inspection `static_analysis` or unconfirmed `human_adopted`).
2. **Unobserved (`missing` / omitted) != `0` / `false` / `[]` / `none`**: Never synthesize defaults for unread fields; never mix unconfirmed `required` target laws into candidates.
3. **Model-level solution != point on nonlinear `Q`/`Z`**: Nonlinear existence outside supported algebraic kernels returns `undetermined` (`nonlinear_point_existence_out_of_scope`), never heuristic guessing.
4. **Multiple solutions != `refuted`, and empty interpretation fiber != universal truth**: Multiple feasible candidates return `established` (`h#0, h#1, ...`); 0 consistent interpretation branches return `undetermined` (`empty_interpretation_fiber`, `vacuously_true_empty_fiber: true`).
5. **Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != real-code proof**: Always apply approved edits to real source, `record` a new snapshot (`v2 extends v1`), `diff`, and run real tests.

- **Clean identifiers without workarounds**: Reject conclusion identifiers (`conclusion_injection`, exit `65`) and putting `fix`ed fields in `allow`. Exclude test code from `observed` facts. Contextual keywords (`version`, `count`, `cost`, `phase`, `limit`, `origin`, etc.) are valid entity/arrow field names directly—do not rename them artificially.

## 4. 4-Stage Freshness Recovery Guardrail

After source files change, follow this strict 4-stage discipline (never overwrite `stale_content` anchors blindly):

1. Detect drift and impact: `archsig status --freshness` and `archsig diff --impact`.
2. Relocate pure line shifts: run `archsig lock --relocate` when anchors are `line_shifted`.
3. Inspect each `stale_content` anchor in source code:
   - If observed semantics/values changed -> record `v2 extends v1` (`archsig record --snapshot v2 --extends v1 ...`).
   - Only if verified unchanged semantically -> rehash that exact anchor: `archsig lock --rehash --anchor "rel/path:L1-L2"`.
   - If `archsig lock --check` (or a `record` warning) reports only `schema_digest_mismatch` after editing `*.atoms` with **0 drifted source anchors**, review the schema impact and run `archsig lock --rehash` once confirmed.
   - **Do not run bare `archsig lock --rehash` without `--anchor`** when drifted source anchors remain unless a human explicitly reviewed and approved all drifted anchors.
4. Compare revisions: `archsig diff v1 v2`.

## 5. Known Boundaries and the 4 Human Decision Gates

- **Boundaries returning `undetermined` (exit `2`) instead of approximating**: unbounded linear `Z` inequalities (`integer_inequality_out_of_scope`; bounded integer difference inequalities are decided directly), nonlinear `Q`/`Z` point existence (`nonlinear_point_existence_out_of_scope`), `verify --all-words` on numeric/unbounded `when`-guarded `operation`s (`guarded_operation_requires_model_check` -> run `tla export`, whereas purely finite-control `Bool`/enum guards with polynomial numeric updates are decided directly), unbounded migration (`unbounded_search_out_of_scope`), SHIGURE resource limits (`resource_limit_exceeded` -> `--limit KEY=N` or decompose).
- **Pause for human approval at the 4 `HumanGate`s (`next_actions[].gate`)**:
  1. `adopt_required_law`: promote an observed rule/convention into an enforced `invariant required`.
  2. `confirm_observation`: confirm a `via llm_candidate` reading or adjudicate conflicting `candidate`s.
  3. `review_constraints_or_scope`: relax invariants, change scope, or resource limits on `refuted`/`undetermined`.
  4. `choose_among_solutions`: select among valid repair candidates (`h#0, h#1, ...`), minimal scopes, or observation plans.
