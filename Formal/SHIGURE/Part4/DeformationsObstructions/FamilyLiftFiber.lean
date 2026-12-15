import Mathlib.Algebra.Algebra.Hom
import Mathlib.Logic.Equiv.Basic

/-!
# Fibers of the affine charts of Setting 12.1

Implementation notes. Use the coefficient operation on semantic objects
as a separate function. Defining it by transporting composition across
the two equivalences would give no comparison with the original operation.
The equivalences can live in larger universes than the coordinate ring.
-/

noncomputable section
namespace SHIGURE.FamilyLift
universe u v w t
variable {k A B R : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R]
  {X : Type v} {Y : Type w} (π : B →ₐ[k] R)
  (e : (A →ₐ[k] B) ≃ X) (r : (A →ₐ[k] R) ≃ Y) (red : X → Y)
  (nat : ∀ f, r (π.comp f) = red (e f)) (y : Y)

/-- Scheme-point lifts of the original datum, with its exact coordinates. -/
abbrev Points := {f : A →ₐ[k] B // π.comp f = r.symm y}

/-- Strict lifts computed by the chart's own semantic reduction. -/
abbrev Solutions := {x : X // red x = y}

include nat in
/-- Reduction to the chosen datum detects precisely the point fiber. -/
theorem reduction (f : A →ₐ[k] B) : π.comp f = r.symm y ↔ red (e f) = y := by
  rw [← nat, r.apply_eq_iff_eq_symm_apply]

/-- Theorem 12.2 on a represented chart, in both directions. -/
def compare : Points π r y ≃ Solutions red y where
  toFun f := ⟨e f.val, (reduction π e r red nat y _).mp f.property⟩
  invFun x := ⟨e.symm x.val, (reduction π e r red nat y _).mpr (by
    rw [Equiv.apply_symm_apply]
    exact x.property)⟩
  left_inv f := Subtype.ext (e.symm_apply_apply f.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

/-- The forward map evaluates the original point without a change of basis. -/
theorem compare_val (f : Points π r y) : (compare π e r red nat y f).val = e f.val := rfl

/-- Recovering the coordinates keeps the given identification. -/
theorem compare_symm_val (x : Solutions red y) :
    ((compare π e r red nat y).symm x).val = e.symm x.val := rfl

end SHIGURE.FamilyLift
