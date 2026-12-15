import Formal.SHIGURE.Part4.HomologicalFoundations.FittingIdeal
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the use of C.11 in Theorem 12.21

Implementation notes. Evaluate the invariant on the full transpose of a
Jacobian presentation and on the actual module of differentials of a prime
field over the integers. Fullness of the ideal alone cannot ensure lifting.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A unit relation already makes the zeroth ideal full. -/
theorem unit_relation (R : Type u) [CommRing R] :
    ofMatrix (Matrix.of (fun _ _ : Fin 1 => (1 : R))) 0 = ⊤ := by
  rw [singleton, Ideal.span_singleton_one]

/-- A zero relation on one generator does not make the zeroth ideal full. -/
theorem zero_relation (R : Type u) [CommRing R] [Nontrivial R] :
    ofMatrix (Matrix.of (fun _ _ : Fin 1 => (0 : R))) 0 ≠ ⊤ := by
  rw [singleton, Ideal.span_singleton_eq_bot.mpr rfl]
  exact bot_ne_top

/-- C.11 applied to the dimensions and transpose in Theorem 12.21(3). -/
theorem transpose_presentation [Module.FinitePresentation R M] {r s : ℕ}
    (J : Matrix (Fin r) (Fin (s+r)) R) (p : (Fin (s+r) → R) →ₗ[R] M)
    (hp : Function.Surjective p) (h : Function.Exact Jᵀ.mulVecLin p) :
    fittingIdeal R M s = minors J r := by
  rw [fittingIdeal_eq _ p hp h, ofMatrix_eq_minors, Fintype.card_fin, Nat.add_sub_cancel_left,
    minors_transpose]

/-- A zero module has full zeroth ideal. Use the empty presentation in C.11. -/
theorem fittingIdeal_zero [Module.FinitePresentation R M] [Subsingleton M] :
    fittingIdeal R M 0 = ⊤ := by
  let D : Matrix (Fin 0) (Fin 0) R := 0
  let p : (Fin 0 → R) →ₗ[R] M := 0
  have hp : Function.Surjective p := fun y => ⟨0, Subsingleton.elim _ _⟩
  have he : Function.Exact D.mulVecLin p :=
    fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  rw [fittingIdeal_eq D p hp he, ofMatrix_top D (by simp)]

/-- A free rank-one module has a proper zeroth ideal. -/
theorem fittingIdeal_free_one (R : Type u) [CommRing R] [Nontrivial R] :
    fittingIdeal R (Fin 1 → R) 0 ≠ ⊤ := by
  let D : Matrix (Fin 1) (Fin 1) R := Matrix.of (fun _ _ => 0)
  let p := LinearMap.id (R := R) (M := Fin 1 → R)
  have he : Function.Exact D.mulVecLin p := by
    intro x
    change x = 0 ↔ ∃ y, D *ᵥ y = x
    rw [show D = 0 from rfl]
    simp [eq_comm]
  rw [fittingIdeal_eq D p Function.surjective_id he]
  exact zero_relation R

/-- The prime-field example after Theorem 12.21. The ideal is full but
even a unital ring map to the square-thickening is impossible. -/
theorem prime_field_no_lift (p : ℕ) [hp : Fact p.Prime] :
    letI := KaehlerDifferential.subsingleton_of_surjective ℤ (ZMod p)
      (ZMod.ringHom_surjective _)
    letI := Module.finitePresentation_of_finite (ZMod p) (KaehlerDifferential ℤ (ZMod p))
    fittingIdeal (ZMod p) (KaehlerDifferential ℤ (ZMod p)) 0 = ⊤ ∧
    IsEmpty (ZMod p →+* ZMod (p^2)) := by
  letI := KaehlerDifferential.subsingleton_of_surjective ℤ (ZMod p)
    (ZMod.ringHom_surjective _)
  refine ⟨fittingIdeal_zero, ⟨fun f => ?_⟩⟩
  have h := congrArg f (ZMod.natCast_self p)
  rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt hp.out.pos
    (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hp.out.pos) h

end SHIGURE.Fitting
