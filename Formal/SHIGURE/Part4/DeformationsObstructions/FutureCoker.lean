import Formal.SHIGURE.Part4.DeformationsObstructions.FutureJacobian

/-! # Different cokernels for Example 12.22 -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open MvPolynomial Request FirstOrder Jet
variable (k : Type u) [Field k]

/-- The first internal row is onto by setting the variation of y. -/
theorem onto : Function.Surjective (internal (law k) 0 (pair 1 0)) := by
  intro a
  refine ⟨pair 0 (a ()), ?_⟩
  funext i
  simp [internal_apply, pair]

/-- The first cokernel is the zero module. -/
theorem trivial : Subsingleton (Coker (law k) 0 (pair 1 0)) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (onto k))

/-- The origin has zero internal derivative. -/
theorem zero_range : LinearMap.range (internal (law k) 0 (pair 0 0)) = ⊥ := by
  rw [LinearMap.range_eq_bot]
  ext u i
  simp [internal_apply]

/-- The remaining equation is a single free scalar at the origin. -/
def scalar : Coker (law k) 0 (pair 0 0) ≃ₗ[k] k :=
  (Submodule.quotEquivOfEqBot _ (zero_range k)).trans (LinearEquiv.funUnique Unit k k)

/-- The requested unit increase gives the nonzero scalar minus one. -/
theorem scalar_obstruction :
    scalar k (obstruction (law k) 0 (pair 0 0) 1) = -1 := external_apply k 0 0 1 ()

end SHIGURE.Future
