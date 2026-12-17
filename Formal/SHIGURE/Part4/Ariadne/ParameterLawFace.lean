import Formal.SHIGURE.Part4.Ariadne.ParameterLawWord

/-! # The affine defect and the core equations in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

/-- Read the specified comparisons at an ambient parameter. -/
def compareAt (f : K.F) : A := c f v

/-- A symbolic signed defect for every primitive face. -/
def defect (f : K.F) : P →ᵃ[k] A :=
  c f + drift M d (K.left f) - drift M d (K.right f)

/-- The affine expression can be evaluated without a valid frame. -/
theorem defect_apply (f : K.F) :
    defect M d K c f v =
      c f v + word (ref M d v) (K.left f) 0 - word (ref M d v) (K.right f) 0 := by
  change c f v + drift M d (K.left f) v - drift M d (K.right f) v = _
  rw [drift_eq, drift_eq]

/-- The linear equations on the two cores are constant in the parameter. -/
theorem align_iff :
    (∀ f, (word (ref M d v) (K.left f)).linear = (word (ref M d v) (K.right f)).linear) ↔
    ∀ f, core M (K.left f) = core M (K.right f) := by
  simp only [word_linear]

variable (h : ∀ f, core M (K.left f) = core M (K.right f))

/-- Actual invertible operations, lifts and specified face comparisons. -/
def actual : Frame K (selection L (ref M d v)) :=
  frame L (ref M d v) K (compareAt v K c) ((align_iff M d v K).mpr h)

/-- Theorem 11.11. Each computed vector is the actual defect
in the projection kernel at the target of the face. -/
theorem defect_eq (f : K.F) :
    label L (ref M d v) (K.tgt f) ((actual L M d v K c h).delta f) =
      defect M d K c f v :=
  (delta L (ref M d v) K (compareAt v K c) ((align_iff M d v K).mpr h) f).trans
    (defect_apply M d v K c f).symm

end SHIGURE.Ariadne.AffineFamily
