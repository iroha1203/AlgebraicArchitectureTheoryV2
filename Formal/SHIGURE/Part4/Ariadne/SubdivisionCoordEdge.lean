import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData

/-! # Splitting off the free first correction in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e)

/-- Every value of the free parameter expands the same old correction. -/
theorem collapse_expand (h : R.C1) (a : F.Mid) :
    F.collapse (F.expand h a) = h := by
  funext b
  by_cases hb : b = e
  · subst b
    rw [F.collapse_pair, F.expand_second, F.expand_first, sub_add_cancel]
  · exact (F.collapse_keep (F.expand h a) ⟨b,hb⟩).trans (F.expand_keep h a ⟨b,hb⟩)

/-- Retaining the first correction recovers every original segment. -/
theorem expand_collapse (h : F.selection.C1) :
    F.expand (F.collapse h) (h (first e)) = h := by
  funext a
  rcases cases_edge e a with ⟨b,rfl⟩ | rfl | rfl
  · exact F.collapse_keep h b
  · rfl
  · rw [F.expand_second, F.collapse_pair, add_sub_cancel_right]

/-- The edge part of the change of coordinates of Theorem 11.12. -/
def edgeEquiv : F.selection.C1 ≃+ R.C1 × F.Mid where
  toFun h := (F.collapse h, h (first e))
  invFun h := F.expand h.1 h.2
  left_inv := F.expand_collapse
  right_inv h := Prod.ext (F.collapse_expand h.1 h.2) rfl
  map_add' h k := Prod.ext (map_add F.collapse h k) rfl

end Factor

end SHIGURE.Ariadne.Subdivision
