import Formal.SHIGURE.Part4.DeformationsObstructions.FuturePoints

/-! # The two actual lift tests in Example 12.22 -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open MvPolynomial Request FirstOrder Jet
variable (k : Type u) [Field k]

/-- At unit prescribed velocity the two internal coefficients must
supply a product whose infinitesimal coefficient is one. -/
theorem product (x y : k) (u : Bool → k) :
    (∀ i, aeval (values 0 (pair x y) 1 u) (law k i) = 0) ↔
      jet x (u false) * jet y (u true) = jet 0 1 := by
  simp [law,values,pair,sub_eq_zero]

/-- The first repair admits the internal values (1,ε). -/
theorem lifted : Nonempty (Solutions (law k) 0 (pair 1 0) 1) := by
  refine ⟨pair 0 1, (product k _ _ _).mpr ?_⟩
  simp [jet_mul, pair]

/-- At the origin every product of two such lifts vanishes. -/
theorem blocked : ¬ Nonempty (Solutions (law k) 0 (pair 0 0) 1) := by
  rintro ⟨u,h⟩
  have e := (product k _ _ _).mp h
  rw [jet_mul, zero_mul, zero_mul, zero_mul, add_zero] at e
  exact zero_ne_one (jet_injective _ e)

end SHIGURE.Future
