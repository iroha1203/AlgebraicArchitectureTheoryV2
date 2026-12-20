import Formal.SHIGURE.Part6.ObservationSufficiency.Ledger
import Formal.SHIGURE.Part6.RepairObservation.Linear.Output

/-! # Repair of the split ledger with the external input fixed

Example 21.8. Compaction must conserve the total of the two coordinates.
The candidate changes the first register and the correction changes the second.

## Implementation notes

The state space, the reading and the repaired operation are those of
the split ledger in Part III. We compare by evaluation on every state,
with external input one. The candidate itself is allowed to break the
balance law, so it need not be a completed ledger.
-/

namespace SHIGURE.Correction.Compact

open SemanticChanges.CompletionCandidates

universe u
variable {R : Type u} [CommRing R]

/-- The candidate primitive operation on the native ledger state. -/
def candidate (v : R) (s : Fin 2 → R) : Fin 2 → R :=
  (finTwoArrowEquiv R).symm (s 0 + v, s 1)

/-- The allowed update to the result of a primitive operation. -/
def adjust (h : R) (s : Fin 2 → R) : Fin 2 → R :=
  (finTwoArrowEquiv R).symm (s 0, s 1 + h)

/-- The two registers after the actual candidate and correction. -/
theorem adjusted (v h : R) (s : Fin 2 → R) :
    finTwoArrowEquiv R (adjust h (candidate v s)) = (s 0 + v, s 1 + h) := by
  rw [adjust, Equiv.apply_symm_apply]
  have e : finTwoArrowEquiv R (candidate v s) = (s 0 + v, s 1) :=
    Equiv.apply_symm_apply _ _
  exact congrArg (fun x : R × R => (x.1, x.2 + h)) e

/-- The allowed question is exactly evaluation of the first register at zero. -/
theorem reply (v : R) : candidate v 0 0 = v := by
  have e : finTwoArrowEquiv R (candidate v 0) = (0 + v, 0) :=
    Equiv.apply_symm_apply _ _
  exact (congrArg Prod.fst e).trans (zero_add v)

/-- The reading of the native ledger changes by v+h, at every state. -/
theorem balance (lam v h : R) (s : Fin 2 → R) :
    let read := (ledgerSplitData lam 0).val.read R
    read (adjust h (candidate v s)) - read s = v + h := by
  dsimp only
  rw [ledgerSplit_read_pair, ledgerSplit_read_pair, adjusted]
  change (s 0 + v + (s 1 + h)) - (s 0 + s 1) = _
  rw [add_add_add_comm, add_sub_cancel_left]

/-- The equation in Example 21.8 has identity differential and negative input. -/
@[simps]
def system (R : Type u) [CommRing R] : Correction R R R R where
  D := LinearMap.id
  B := -LinearMap.id
  b := 0

/-- There is exactly one permissible numerical answer at each input. -/
theorem valid (v h : R) : (system R).Valid v (some h) ↔ h = -v := by
  change h = 0 + -v ↔ _
  rw [zero_add]

/-- Satisfaction of the equation is equivalent to the original balance law. -/
theorem conserves (lam v h : R) :
    (system R).Valid v (some h) ↔
      ∀ s, (ledgerSplitData lam 0).val.read R (adjust h (candidate v s)) =
        (ledgerSplitData lam 0).val.read R s := by
  rw [valid]
  constructor
  · intro good s
    rw [← sub_eq_zero, balance, good, add_neg_cancel]
  · intro law
    have e := law 0
    rw [← sub_eq_zero, balance, add_eq_zero_iff_neg_eq] at e
    exact e.symm

/-- The actual repair coincides with the original split compaction. -/
theorem repaired (lam v : R) (s : Fin 2 → R) :
    adjust (-v) (candidate v s) = (ledgerSplitData lam v).val.step R .compact s 1 := by
  apply (finTwoArrowEquiv R).injective
  rw [adjusted, ledgerSplit_step_pair]
  change _ = (s 0 + v * 1, s 1 - v * 1)
  rw [mul_one, sub_eq_add_neg]

/-- A nonzero increment cannot be left uncorrected. -/
theorem rejected (v : R) (hv : v ≠ 0) : ¬ (system R).Valid v (some 0) := by
  rw [valid, eq_comm, neg_eq_zero]
  exact hv

end SHIGURE.Correction.Compact
