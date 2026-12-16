import Formal.SHIGURE.Part4.Ariadne.RuleRecordData

/-! # The comparison groupoid before admissibility in Definition 8.1 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
namespace Comparison
variable {A B : Record H L S W}

/-- The inverse acts by subtracting the translations of the original comparison. -/
def reverse (f : Comparison A B) : Comparison B A where
  raw := f.raw.reverse
  pointed x hx := by
    change 0 - f.raw.app x 0 = 0
    rw [f.pointed x hx, sub_zero]
  reference e he b := by
    apply (f.raw.bijective e.val.2.1).injective
    change f.raw.app _ (R.edgeRho e.val b - f.raw.offset e.val.2.1) =
      f.raw.app _ (R.edgeRho e.val (b - f.raw.offset e.val.1))
    rw [f.reference e he, f.raw.translation, sub_add_cancel, f.raw.translation, sub_add_cancel]

/-- Inverse after forward acts as the identity at every vertex. -/
theorem compose_reverse (f : Comparison A B) : compose f f.reverse = identity A := by
  apply ext
  intro x b
  change f.raw.app x b - f.raw.offset x = b
  rw [f.raw.translation, add_sub_cancel_right]

/-- Forward after inverse acts as the identity at every vertex. -/
theorem reverse_compose (f : Comparison A B) : compose f.reverse f = identity B := by
  apply ext
  intro x b
  change f.raw.app x (b - f.raw.offset x) = b
  rw [f.raw.translation, sub_add_cancel]

end Comparison

/-- The raw comparison groupoid of Definition 8.1, retaining unsuccessful outputs. -/
instance recordGroupoid : Groupoid (Record H L S W) where
  Hom := Comparison
  id := Comparison.identity
  comp := Comparison.compose
  inv := Comparison.reverse
  id_comp _ := Comparison.ext fun _ _ => rfl
  comp_id _ := Comparison.ext fun _ _ => rfl
  assoc _ _ _ := Comparison.ext fun _ _ => rfl
  inv_comp := Comparison.reverse_compose
  comp_inv := Comparison.compose_reverse

end ActionRule
end SHIGURE.Ariadne
