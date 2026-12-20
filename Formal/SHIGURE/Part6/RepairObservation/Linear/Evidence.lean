import Formal.SHIGURE.Part6.RepairObservation.Linear.Evaluation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Impossibility detected by a linear functional

Theorem 21.3. Work with the algebraic dual over an arbitrary field,
without any dimension restriction on any of the three spaces.

## Implementation notes

The only separation argument takes place on the ordinary cokernel.
We use projectivity of vector spaces to normalize a separating functional.
The pullback is then an element of the original dual, vanishing on all
allowed corrections. The converse works without choosing any bases.
-/

namespace SHIGURE.Correction

open Module

variable {R V H Y : Type*} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- A left null vector vanishes on every solvable right hand side. -/
theorem annihilates {ψ : Dual R Y} (hψ : ψ.comp E.D = 0) {v : V} (hv : E.Solvable v) :
    ψ (E.rhs v) = 0 := by
  obtain ⟨h, hh⟩ := hv
  rw [← hh]
  exact LinearMap.congr_fun hψ h

/-- Theorem 21.3. The value on the obstructed input can be prescribed to be one. -/
theorem normalized {v : V} (hv : ¬ E.Solvable v) :
    ∃ ψ : Dual R Y, ψ.comp E.D = 0 ∧ ψ (E.rhs v) = 1 := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one R ((E.solvable_iff v).not.mp hv)
  refine ⟨f.comp (LinearMap.range E.D).mkQ, LinearMap.ext fun h => ?_, hf⟩
  have hz : (LinearMap.range E.D).mkQ (E.D h) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨h, rfl⟩
  exact (congrArg f hz).trans (map_zero _)

/-- Theorem 21.3, both directions of the dual test. -/
theorem impossible_iff (v : V) :
    ¬ E.Solvable v ↔ ∃ ψ : Dual R Y, ψ.comp E.D = 0 ∧ ψ (E.rhs v) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, e⟩ := E.normalized h
    exact ⟨ψ, hψ, e.symm ▸ one_ne_zero⟩
  · rintro ⟨ψ, hψ, ne⟩ h
    exact ne (E.annihilates hψ h)

/-- Vanishing of every period on a difference detects the obstruction
kernel. It need not force the input operator itself to vanish. -/
theorem all_zero_iff (n : V) :
    (∀ ψ : Dual R Y, ψ.comp E.D = 0 → ψ (E.B n) = 0) ↔ E.direction n = 0 := by
  rw [E.direction_eq_zero]
  constructor
  · intro h
    by_contra bad
    have hn : ¬ ({ E with b := 0 } : Correction R V H Y).Solvable n := by
      rw [solvable_iff_mem, E.homogeneous_rhs]
      exact bad
    obtain ⟨ψ, hψ, ne⟩ := (({ E with b := 0 } : Correction R V H Y).impossible_iff n).mp hn
    apply ne
    rw [E.homogeneous_rhs]
    exact h ψ hψ
  · rintro ⟨x, hx⟩ ψ hψ
    rw [← hx]
    exact LinearMap.congr_fun hψ x

end SHIGURE.Correction
