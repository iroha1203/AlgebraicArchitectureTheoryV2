import Formal.SHIGURE.Part4.DeformationsObstructions.FutureDemand

/-! # The two derivative blocks of Example 12.22 -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open MvPolynomial Request FirstOrder Jet
variable (k : Type u) [Field k]

/-- The internal row has entries (y,x), in that order. -/
theorem internal_apply (x y : k) (u : Bool → k) (i : Unit) :
    internal (law k) 0 (pair x y) u i = y * u false + x * u true := by
  change (row (Sum.elim (pair x y) (0 : Unit → k)) (law k i) ∘ Sum.inl) ⬝ᵥ u = _
  simp [dotProduct, row, law, pderiv_X, pair, add_comm]

/-- The prescribed row is minus the identity. -/
theorem external_apply (x y : k) (τ : Unit → k) (i : Unit) :
    external (law k) 0 (pair x y) τ i = -τ i := by
  change (row (Sum.elim (pair x y) (0 : Unit → k)) (law k i) ∘ Sum.inr) ⬝ᵥ τ = _
  simp [dotProduct, row, law, pderiv_X]

end SHIGURE.Future
