import Formal.SHIGURE.Part4.Ariadne.ParameterLawFace

/-! # Primitive tests on the fixed subpresentation in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

variable (h : ∀ f, core M (K.left f) = core M (K.right f))

/-- The admissible parameters must preserve precisely the laws on
the fixed part. Each condition is an affine equation in the ambient space. -/
theorem fixed_iff (U : Closed K) :
    U.Fixed (actual L M d v K c h) ↔ ∀ f ∈ U.faces, defect M d K c f v = 0 := by
  refine (AffineTower.fixed_iff L (ref M d v) K (compareAt v K c)
    ((align_iff M d v K).mpr h) U).trans ?_
  simp only [defect_apply, sub_eq_zero]
  rfl

/-- Formula (11.1) in the coordinates of the family does not depend
on the translations chosen by the parameter. -/
theorem transport (a : Path x y) (b : (selection L (ref M d v)).A x) :
    label L (ref M d v) y ((selection L (ref M d v)).rho a b) =
      core M a (label L (ref M d v) x b) := by
  rw [AffineTower.transport, word_linear]

end SHIGURE.Ariadne.AffineFamily
