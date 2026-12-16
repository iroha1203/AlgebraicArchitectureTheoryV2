import Formal.SHIGURE.Part4.Ariadne.PastingScript

/-! # Concatenating scripts in Setting 11.1 and Construction 11.2 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

variable {a b d : Path x y} (c : Script K.toFaces a b) (e : Script K.toFaces b d)

/-- Composition of actual comparisons follows the order of application. -/
theorem paste_comp :
    H.paste (@Path.comp _ (K.toFaces.steps x y) _ _ _ c e) = H.paste e * H.paste c := by
  letI := K.toFaces.steps x y
  induction e with
  | nil => exact (one_mul _).symm
  | cons _ _ ih => rw [Path.comp_cons, paste, paste, ih, mul_assoc]

/-- The accumulated contribution of the two scripts is the sum of their contributions. -/
theorem total_comp (R : Selection p q X) (h : ∀ f : K.F, R.A (K.tgt f)) :
    total R (K := K) h (@Path.comp _ (K.toFaces.steps x y) _ _ _ c e) =
    total R (K := K) h c + total R (K := K) h e := by
  letI := K.toFaces.steps x y
  induction e with
  | nil => exact (add_zero _).symm
  | cons _ _ ih => rw [Path.comp_cons, total, total, ih, add_assoc]

end Frame
end SHIGURE.Ariadne
