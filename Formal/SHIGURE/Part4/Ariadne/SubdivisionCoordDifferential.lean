import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordPath
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordVertex
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordEdge
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameWeight
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace

/-! # The degree zero and one differentials in Theorem 11.12 -/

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

/-- Intermediate vertex corrections cancel along the substituted word.
The contraction of the displacement is the old vertex displacement. -/
theorem collapse_d0 (b : F.selection.C0) :
    F.collapse (F.selection.d0 b) = R.d0 (F.restrictVertex b) := by
  funext a
  have h := F.T_eq (F.selection.d0 b) a.2.2.toPath
  rw [Selection.T_d0, F.rho_eq, Selection.T_edge] at h
  exact h.symm

/-- The extra vertex coordinate maps to the extra edge coordinate by
the identity, with no component in the original edge space. -/
theorem vertex_square (b : F.selection.C0) :
    F.edgeEquiv (F.selection.d0 b) = (R.d0 (F.vertexEquiv b).1, (F.vertexEquiv b).2) :=
  Prod.ext (F.collapse_d0 b) (F.gap_eq b)

/-- The face differential only sees the contracted correction. -/
theorem collapse_d1 (K : Cells V) (h : F.selection.C1) :
    F.selection.d1 (shape e K) h = F.faces K (R.d1 K (F.collapse h)) := by
  funext f
  rcases f with f | f
  · exact congrArg₂ (· - ·) (F.T_eq h (K.left f)) (F.T_eq h (K.right f))
  · exact Empty.elim f

/-- Varying the free first label cannot alter any face differential. -/
theorem expand_d1 (K : Cells V) (h : R.C1) (a : F.Mid) :
    F.selection.d1 (shape e K) (F.expand h a) = F.faces K (R.d1 K h) := by
  rw [F.collapse_d1, F.collapse_expand]

end Factor

end SHIGURE.Ariadne.Subdivision
