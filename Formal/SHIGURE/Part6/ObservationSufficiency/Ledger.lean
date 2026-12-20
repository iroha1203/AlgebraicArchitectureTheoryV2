import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerWordConnection
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Two observations of the actual split ledger

Example 20.3. At a marked state the public projection hides both
coefficients. Reading the first coordinate in the given basis recovers
both by two experiments starting from the zero state.

## Implementation notes

We evaluate the independent candidate of Example 8.7 on its native state
space. The comparison with the original two-coordinate operations is
the one used for the translation of arbitrary execution words in Part III.
-/

namespace SHIGURE.Query.Ledger

open SemanticChanges.CompletionCandidates

universe u

variable {R : Type u} [CommRing R]

/-- Example 20.3. The update adds just the external input to the balance. -/
theorem read_apply (lam mu : R) (v : Fin 2 → R) (a : R) :
    (ledgerSplitData lam mu).val.read R
      ((ledgerSplitData lam mu).val.step R .apply v a) = v 0 + v 1 + a := by
  rw [ledgerSplit_read_pair, ledgerSplit_step_pair]
  change (v 0 + lam * a) + (v 1 + (1 - lam) * a) = _
  rw [add_add_add_comm, ← add_mul, add_sub_cancel, one_mul]

/-- Example 20.3. Compaction leaves the public balance unchanged. -/
theorem read_compact (lam mu : R) (v : Fin 2 → R) (t : R) :
    (ledgerSplitData lam mu).val.read R
      ((ledgerSplitData lam mu).val.step R .compact v t) = v 0 + v 1 := by
  rw [ledgerSplit_read_pair, ledgerSplit_step_pair]
  change (v 0 + mu * t) + (v 1 - mu * t) = _
  rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]

/-- Example 20.3. The basis and zero state are fixed in both trials. -/
theorem first_coordinates (lam mu : R) :
    (ledgerSplitData lam mu).val.step R .apply 0 1 0 = lam ∧
    (ledgerSplitData lam mu).val.step R .compact 0 1 0 = mu := by
  constructor
  · have e := congrArg Prod.fst (ledgerSplit_step_pair lam mu .apply 0 1)
    change (ledgerSplitData lam mu).val.step R .apply 0 1 0 = 0 + lam * 1 at e
    exact e.trans (by rw [zero_add, mul_one])
  · have e := congrArg Prod.fst (ledgerSplit_step_pair lam mu .compact 0 1)
    change (ledgerSplitData lam mu).val.step R .compact 0 1 0 = 0 + mu * 1 at e
    exact e.trans (by rw [zero_add, mul_one])

/-- Even knowing the public replies to every pair of one-step experiments
does not determine the parameters over a nontrivial ring. -/
theorem insufficient [Nontrivial R] :
    ¬ Sufficient (fun c : R × R => fun (v : Fin 2 → R) (a t : R) =>
      let L := (ledgerSplitData c.1 c.2).val
      (L.read R (L.step R .apply v a), L.read R (L.step R .compact v t))) id := by
  intro h
  have eq : ((0, 0) : R × R) = (1, 1) := h (by
    funext v a t
    simp only [read_apply, read_compact])
  exact zero_ne_one (congrArg Prod.fst eq)

/-- The two coordinate readings together already determine the parameters. -/
theorem sufficient :
    Sufficient (fun c : R × R =>
      let L := (ledgerSplitData c.1 c.2).val
      (L.step R .apply 0 1 0, L.step R .compact 0 1 0)) id := by
  rintro ⟨l, m⟩ ⟨l', m'⟩ h
  change (_, _) = (_, _) at h
  simpa only [(first_coordinates l m).1, (first_coordinates l m).2,
    (first_coordinates l' m').1, (first_coordinates l' m').2] using h

end SHIGURE.Query.Ledger
