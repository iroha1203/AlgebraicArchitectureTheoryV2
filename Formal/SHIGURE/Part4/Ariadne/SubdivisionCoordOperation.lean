import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordPath
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordEdge

/-! # Two corrected factors recover one actual operation in Theorem 11.12 -/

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

/-- The two actual corrected factors compose to the corrected old
reference operation with label h₂ + ρ₂ h₁. -/
theorem adjusted_pair (h : F.selection.C1) :
    F.selection.adjusted h (first e) ≫ F.selection.adjusted h (second e) =
      R.base e ≫ R.act (F.collapse h e) := by
  have a := F.adjusted_eq h e.2.2.toPath
  rw [Operations.path_edge] at a
  change Operations.path (F.selection.adjusted h) (Path.nil.comp (word e e)) = _ at a
  rw [word_self, Path.nil_comp] at a
  change (𝟙 _ ≫ F.selection.adjusted h (first e)) ≫ F.selection.adjusted h (second e) =
    R.adjusted (F.collapse h) e at a
  rw [Category.id_comp] at a
  exact a

/-- Actual composite after expanding with any value at the new vertex. -/
theorem expanded_path (h : R.C1) (b : F.Mid) (a : Path x y) :
    Operations.path (F.selection.adjusted (F.expand h b)) ((insert e).path a) =
      Operations.path (R.adjusted h) a := by
  rw [F.adjusted_eq, F.collapse_expand]

/-- Old based loops keep their holonomy as actual endomorphisms. -/
theorem holonomy (h : F.selection.C1) (a : Path x x) :
    Operations.path (F.selection.adjusted h) ((insert e).path a) =
      Operations.path (R.adjusted (F.collapse h)) a :=
  F.adjusted_eq h a

end Factor

end SHIGURE.Ariadne.Subdivision
