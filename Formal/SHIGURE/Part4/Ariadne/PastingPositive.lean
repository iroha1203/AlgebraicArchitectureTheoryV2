import Formal.SHIGURE.Part4.Ariadne.PastingStep

/-! # A single positive application of the actual face law in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

/-- Put the specified paths on both sides of equation (11.2).
Only the suffix transports the defect. -/
theorem positive (f : K.F) (a : Path x (K.src f)) (b : Path (K.tgt f) y) :
    R.path ((a.comp (K.left f)).comp b) ≫ arrow (H.suffix f b) =
      R.path ((a.comp (K.right f)).comp b) ≫ R.act (R.rho b (H.delta f)) := by
  simp only [R.path_comp, Category.assoc, H.suffix_spec, R.rho_spec]
  rw [← Category.assoc (R.path (K.left f)), H.delta_spec, Category.assoc]

end Frame
end SHIGURE.Ariadne
