# Observation Discipline and Practical Procedures

## 1. Reading Code in Usage Context

Do not group components by identifier similarity alone. Always read three elements as a unit:

1. **Operations (`operation`)**: preconditions (`when` guards), state updates (`x.f'`), and normal/error/no-op exits.
2. **Shared state (`entity` / `expose`)**: initial values, ownership (`owned by`), externally visible reads, and mutation paths.
3. **Design rules (`invariant`)**: rule rationale (specification / design convention / observed implementation behavior), applicability guard `when`, and exceptions.

- Never mix test code, generated artifacts, or temporary logs into `observed` facts.
- Do not assume similarly named entities are identical; record suspected aliases as `candidate alias a == b` and decide contextual equivalence with `archsig triage --aliases`.

---

## 2. Freshness Lifecycle with `archsig lock`

`archsig.lock` records the canonical vocabulary digest plus each `@ "rel/path:L1-L2"` anchor's 0-based UTF-8 `byte_span` and `excerpt_digest`.

| State | `status --freshness` Class | Recommended Next Action |
| --- | --- | --- |
| Both content and line range match | `fresh` | Ready for strict `--locked` verification |
| Only line numbers shifted (unique identical excerpt in file) | `line_shifted` | Run `archsig lock --relocate` (atomically updates `.archmap` ranges and `archsig.lock`) |
| Referenced content changed (or multiple identical excerpts exist) | `stale_content` | Run `archsig diff --impact`, re-observe updated code, then after human confirmation run `archsig lock --rehash [--anchor "path:L1-L2"]` |
| Referenced file does not exist | `missing_file` | Fix the path or remove the stale record via `record --remove` |

Key rules:
- **No silent overwrites**: Default `archsig lock` and `archsig record` stop without overwriting `excerpt_digest` if any existing anchor has drifted.
- **Strict CI mode**: Passing `--locked` rejects even a 1-byte drift or unlocked anchor with `lock_stale` (exit `65`).

---

## 3. Impact Analysis (`diff --impact`) and Revision Comparison (`diff s1 s2`)

- **Precise impact extraction**: `archsig diff --impact` (or `--changed PATH`) traces the Unified IR bidirectional dependency graph to report only snapshots and Law declarations affected by changed files.
- **Revision diff and SNF reuse**: Never overwrite the previous snapshot after code edits. Record a new snapshot with `archsig record --snapshot v2 --extends v1 ...` and run `archsig diff v1 v2 [--snf-reuse]` to inspect fixes, regressions, changed slots, and SNF reuse when operators are unchanged.

---

## 4. Observation Sufficiency and the 5 Non-Confusion Rules

- **Check whether exposed reads split verdicts**: Run `archsig plan-obs --check-fibers --expose <Law.Expose> --target <Law.Invariant>` to check for counterexample pairs with identical exposed reads but different Law verdicts.
- **5 non-confusion rules**:
  1. **Unobserved (`missing`) != `0` / `false` / `[]` / `none`**
  2. **Model-level candidate existence != existence of `Q` / `Z` points** (nonlinear polynomials return `nonlinear_point_existence_out_of_scope`)
  3. **Multiple solutions != no solution (`refuted`)** (multiple candidates return `established` with `h#0, h#1, ...`)
  4. **Empty fiber (0 consistent branches) != holds under all interpretations** (`undetermined`, `empty_interpretation_fiber`, `vacuously_true_empty_fiber: true`)
  5. **Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != proof of real-code runtime behavior**
