import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTaylor

/-! # The cokernel criterion of Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type*} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

variable [Fintype T] [Fintype Z]

/-- The obstruction is zero exactly when the internal block can
cancel the prescribed term. The minus sign acts on the solution. -/
theorem zero_iff :
    obstruction F t z τ = 0 ↔ ∃ u, external F t z τ + internal F t z u = 0 := by
  rw [obstruction_zero_iff_mem]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨-u,by rw [map_neg,hu,add_neg_cancel]⟩
  · rintro ⟨u,hu⟩
    exact ⟨-u,by rw [map_neg,← eq_neg_of_add_eq_zero_left hu]⟩

/-- A prescribed variation has an actual internal lift over the dual
numbers if and only if its specified cokernel class vanishes. -/
theorem exists_iff (h : Solves F t z) :
    Nonempty (Solutions F t z τ) ↔ obstruction F t z τ = 0 := by
  rw [zero_iff]
  exact ⟨fun ⟨u,hu⟩ => ⟨u,(solves_iff F t z τ h u).mp hu⟩,
    fun ⟨u,hu⟩ => ⟨u,(solves_iff F t z τ h u).mpr hu⟩⟩

end SHIGURE.Request
