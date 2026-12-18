import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCokernel
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirection

/-! # Tests for tangency and vanishing in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)

/-- Vanishing of the derivative along every relation is equivalent to
membership in T. It suffices to test the actual relation ideal. -/
theorem tangent_iff [Fintype ι] (v : Ambient ι k) :
    v ∈ Tangent S ↔ ∀ x : S.toExtension.ker, (terms (center S) x.val).d v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    rw [← jacobian_apply,h]
    rfl
  · intro h
    apply read_ext
    intro x
    rw [jacobian_apply,h]
    rfl

omit [IsScalarTower k A k] in
/-- Vanishing in O is precisely solvability with a correction of
the sign used in Theorem 12.16. -/
theorem class_zero (f : Functional S) :
    classOf S f = 0 ↔ ∃ w, jacobian S w + f = 0 := by
  change (LinearMap.range (jacobian S)).mkQ f = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨-x,by rw [map_neg,neg_add_cancel]⟩
  · rintro ⟨x,h⟩
    exact ⟨-x,by rw [map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]⟩

end SHIGURE.Mixed
