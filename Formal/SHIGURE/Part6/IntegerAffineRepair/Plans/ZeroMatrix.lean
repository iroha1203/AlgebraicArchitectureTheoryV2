import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.FreeRows
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Period
import Formal.SHIGURE.Part6.RepairObservation.Effective.Integer

/-! # No fixed list of residue rows for the scalar zero matrix

## Implementation notes

Example 21.26(3). Apply the common period to the actual question
homomorphisms and then to the compiler's own finite list of pivot
observations. This gives a negative test on a lattice with redundant
generators, without knowing which Smith basis was computed.
-/

namespace SHIGURE.Correction.Effective.Integer

open Matrix Smith IntegerAffineRepair.Obstruction

/-- Retain the same integer line, replacing the coefficient of the
unknown correction by zero. -/
def zeroSystem : Data ℤ 1 1 1 2 := {data with D := 0}

/-- Only input zero can be corrected. -/
theorem zeroSystem_iff (v : Fin 1 → ℤ) : zeroSystem.E.Solvable v ↔ v = 0 := by
  change (∃ h, (0 : Mat ℤ 1 1) *ᵥ h = 0 + (1 : Mat ℤ 1 1) *ᵥ v) ↔ _
  simp [eq_comm]

/-- With no exact row, even the full decision scan fails. -/
theorem no_residue_scan {J : Type*} [Fintype J] [LinearOrder J] (O : Rows ℤ J 1)
    (nonzero : ∀ j, O.m j ≠ 0) :
    zeroSystem.decisionFailure integerStrategy O Finset.univ ≠ none := by
  let d := fun j => (O.m j).natAbs
  let line : ℤ →+ (Fin 1 → ℤ) := AddMonoidHom.mk' (fun v _ => v) fun _ _ => rfl
  let read : ∀ j, ℤ →+ ZMod (d j) := fun j => (O.ask j).comp line
  have pos : 0 < Period.period d := Period.period_pos d fun j =>
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (nonzero j))
  let u := line (Period.period d)
  have hu : O.observe Finset.univ u = 0 := by
    have e := Period.equal_readings d read
    have he : O.observe Finset.univ (line 0) = O.observe Finset.univ u :=
      (O.observe_univ_iff _ _).mpr (congrFun e)
    rw [map_zero, map_zero] at he
    exact he.symm
  intro ok
  have hh : zeroSystem.Hidden O Finset.univ u :=
    ⟨direction _, (O.observe_zero_iff _ _).mp hu⟩
  have h := (zeroSystem.decisionFailure_none_iff _ _ _).mp ok u hh
  obtain ⟨a, ha⟩ := h
  change (0 : Mat ℤ 1 1) *ᵥ a = (1 : Mat ℤ 1 1) *ᵥ u at ha
  rw [zero_mulVec, one_mulVec] at ha
  have eq : (0 : ℤ) = Period.period d := congrFun ha 0
  omega

/-- The free-column test rejects this family, even when there are
no pivot rows from which to build a residue question. -/
theorem zeroSystem_free : zeroSystem.freeVanishes = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact no_residue_scan zeroSystem.integral.residueRows
    (fun i => (zeroSystem.integral.residueRows_positive i).ne')
    (zeroSystem.freeVanishes_decision h).1

end SHIGURE.Correction.Effective.Integer
