# Observation Discipline and Freshness Recovery

Layer boundaries, `Origin` provenance rules, the 5 non-confusion rules, and conclusion-injection prohibitions are defined once in [Core Rules](core-rules.md).

## 1. Reading Source Code in Usage Context

Never group components by naming similarity alone. Inspect three units together:

1. **Operations (`operation`)**: entry preconditions (`when`), mutations (`x.f'`), and error/early-exit paths.
2. **Shared state (`entity` / `expose`)**: initial values, ownership (`owned by`), external visibility (`expose`), and all mutating callers.
3. **Design rules (`invariant`)**: rationale (`specification` vs design rule vs observed behavior), `when` applicability guard, and documented exceptions.

- Exclude test files, mocks, and temporary test logs from `observed` facts.
- When two identifiers may or may not alias, record `candidate alias a == b` (`--candidate --alias a==b`) and evaluate contextual equivalence with `archsig triage --aliases`.
- When an `llm_candidate` observation disagrees with an existing `static_analysis` or `human_adopted` definite fact on the same slot, `archsig record` blocks silent overwrites (`cross_origin_overwrite_blocked`, exit `65`) and emits `--candidate` + `archsig triage` `next_actions`.

## 2. 4-Stage `archsig lock` Freshness Recovery Discipline

`archsig.lock` stores canonical vocabulary digests plus each `@ "rel/path:L1-L2"` anchor's UTF-8 `byte_span` and `excerpt_digest`.

| Freshness Status | Cause | Required Action |
| --- | --- | --- |
| `fresh` | Content and lines match lock | Safe for strict `--locked` execution |
| `line_shifted` | Only line numbers moved (unique excerpt match in file) | Run `archsig lock --relocate` (rewrites `.archmap` ranges and `archsig.lock` atomically; succeeds with warning findings for unrelated skipped `stale_content` anchors) |
| `stale_content` | Referenced lines changed or duplicate excerpt ambiguity exists | **Never overwrite blindly.** Inspect the cited lines and follow Stages 1–4 below |
| `missing_file` | Referenced source file removed or moved | Update path or remove record with `archsig record --remove ...` |

### Strict 4-Stage Recovery Workflow

1. **Detect & scope**: Run `archsig status --freshness` and `archsig diff --impact` (`--changed-diff PATH|-` for hunk-level precision, or `--changed PATH|-`) to list affected anchors and Law declarations.
2. **Relocate shifts**: Run `archsig lock --relocate` for `line_shifted` anchors.
3. **Inspect every `stale_content` anchor individually**:
   - **If code semantics or values changed**: re-observe via `archsig record` with explicit `--at path:L1-L2` (or `v2 extends v1`), which atomically syncs the explicitly re-observed anchor in `archsig.lock` while preserving un-reobserved drifted anchors.
   - **Only if re-reading confirms observed facts are unchanged** (e.g., comment/whitespace edit on anchored lines): rehash **only that verified anchor**:
     ```sh
     archsig lock --rehash --anchor "src/service.rs:12-28"
     ```
   - **Prohibition**: Do **not** run bare `archsig lock --rehash` without `--anchor` unless a human explicitly reviewed and approved all drifted anchors. Default `archsig lock` refuses to clobber drifted anchors (exit `1`), and CI `--locked` fails fast with `lock_stale` (exit `65`).
4. **Compare revisions**: Run `archsig diff v1 v2 [--snf-reuse]` to confirm fixes without regressions (never overwrite `v1` in place after behavioral edits).

## 3. Public-Boundary Observation Sufficiency

To verify whether `expose` declarations distinguish every Law verdict without hidden state ambiguity, run:

```sh
archsig plan-obs --check-fibers --expose Rules.pub_api --target Rules.invariant_name
```
