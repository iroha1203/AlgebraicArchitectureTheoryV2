import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeEdges
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex

/-! # Scoped vertex coordinates and the first differential in Theorem 11.12 -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)

include h in
/-- Vanishing on the fixed vertices is detected on the old vertices,
since the subdivided edge lies outside the fixed part. -/
theorem fixed_vertices (b : F.selection.C0) :
    b ∈ (layout e L).P.rel0 F.selection ↔ F.restrictVertex b ∈ L.P.rel0 R := by
  constructor
  · intro hb
    funext a
    exact congrFun (show (layout e L).P.cut0 F.selection b = 0 from hb)
      ⟨Node.old a.val, a.property⟩
  · intro hb
    funext a
    rcases a with ⟨x, hx⟩
    cases x with
    | old v => exact congrFun (show L.P.cut0 R (F.restrictVertex b) = 0 from hb) ⟨v, hx⟩
    | mid => exact False.elim (h.1 hx)

/-- The fixed vertex condition and the forbidden edge test on the
differential of (11.4) both descend along restriction to old vertices. -/
theorem scoped_vertices (b : F.selection.C0) :
    b ∈ (layout e L).C0 F.selection (scope e L h S) ↔
      F.restrictVertex b ∈ L.C0 R S := by
  rw [Layout.mem_C0, Layout.mem_C0, F.fixed_vertices L h, F.scoped_edges L h S,
    F.collapse_d0]

/-- Splitting off the displacement on the first segment leaves the
original scoped vertex cochains and an unrestricted middle coordinate. -/
def vertexScope : (layout e L).C0 F.selection (scope e L h S) ≃+
    L.C0 R S × F.Mid :=
  restrictPair F.vertexEquiv _ _ (F.scoped_vertices L h S)

/-- In the scoped coordinates the first differential acts by the old
differential and the identity on the middle group. -/
theorem relative_d0 (b : (layout e L).C0 F.selection (scope e L h S)) :
    F.edgeScope L h S ((layout e L).d0 F.selection (scope e L h S) b) =
      (L.d0 R S (F.vertexScope L h S b).1, (F.vertexScope L h S b).2) :=
  Prod.ext (Subtype.ext (F.collapse_d0 b.val)) (F.gap_eq b.val)

end Factor

end SHIGURE.Ariadne.Subdivision
