import Formal.SHIGURE.Part4.Ariadne.PastingPositive

/-! # Reverse applications in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

/-- Reversing the comparison in (11.2) negates the transported defect. -/
theorem negative (f : K.F) (a : Path x (K.src f)) (b : Path (K.tgt f) y) :
    R.path ((a.comp (K.right f)).comp b) ≫ arrow ((H.suffix f b)⁻¹) =
      R.path ((a.comp (K.left f)).comp b) ≫ R.act (-R.rho b (H.delta f)) := by
  apply (cancel_mono (H.suffix f b).val.hom).mp
  rw [Category.assoc, show arrow ((H.suffix f b)⁻¹) = (H.suffix f b).val.inv from rfl,
    Iso.inv_hom_id, Category.comp_id]
  change _ = _ ≫ arrow (H.suffix f b)
  rw [Category.assoc, H.suffix_central, ← Category.assoc, H.positive, Category.assoc,
    ← R.act_add, neg_add_cancel, R.act_zero, Category.comp_id]

/-- The comparison acts by the signed contribution of this step. -/
theorem move_spec {a b : Path x y} (e : Step K.toFaces a b) :
    R.path a ≫ arrow (H.move e) =
      R.path b ≫ R.act (weight R (K := K) H.delta e) := by
  cases e with
  | positive f l r => exact H.positive f l r
  | negative f l r => exact H.negative f l r

end Frame
end SHIGURE.Ariadne
