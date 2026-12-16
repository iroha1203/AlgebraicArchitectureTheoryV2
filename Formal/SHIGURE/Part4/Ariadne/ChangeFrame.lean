import Formal.SHIGURE.Part4.Ariadne.ChangeReference

/-! # The actual defect of the new frame in Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Frame
variable (H : Frame K R) (a : R.C1)

/-- Keep the specified comparisons and prove alignment and bijectivity
for the new reference operations. -/
def rebase : Frame K (R.rebase a) where
  bijective e := by
    have h : ⇑((R.rebase a).edgeRho e) = ⇑(R.edgeRho e) :=
      funext (R.rebase_rho a e.2.2.toPath)
    rw [h]
    exact H.bijective e
  compare := H.compare
  aligns f := by
    rw [R.rebase_path, R.rebase_path, p.map_comp, p.map_comp, R.act_map, Category.comp_id,
      p.map_comp, R.act_map, Category.comp_id, ← p.map_comp]
    exact H.aligns f
  central := H.central

/-- Uniqueness of (11.2) identifies the actual new defect, including its sign. -/
theorem rebase_delta : (H.rebase a).delta = H.delta + R.d1 K a := by
  funext f
  symm
  apply (H.rebase a).delta_unique
  change Operations.path (R.rebase a).base _ ≫ arrow (H.compare f) =
    Operations.path (R.rebase a).base _ ≫ R.act _
  rw [R.rebase_base]
  exact H.adjusted_spec a f

end Frame
end SHIGURE.Ariadne
