import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeRestrict
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeLayout
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordEdge

/-! # Fixed edges and forbidden candidates in Theorem 11.12 -/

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
/-- Both new edges are outside the fixed part. Every old fixed entry
has exactly one remaining edge, with the same correction. -/
theorem fixed_edges (a : F.selection.C1) :
    a ∈ (layout e L).P.rel1 F.selection ↔ F.collapse a ∈ L.P.rel1 R := by
  constructor
  · intro ha
    funext b
    let t : Rest e := ⟨b.val, fun g => h.1 (g ▸ b.property)⟩
    exact (F.collapse_keep a t).trans
      (congrFun (show (layout e L).P.cut1 F.selection a = 0 from ha)
        ⟨keep e t, b.property⟩)
  · intro ha
    funext b
    let t : Rest e := ⟨project e b.val, fun g => h.1 (g ▸
      (show project e b.val ∈ L.P.edges from b.property))⟩
    change a b.val = 0
    have hb : b.val = keep e t := (project_eq e b.val t).mp rfl
    rw [hb]
    exact (F.collapse_keep a t).symm.trans
      (congrFun (show L.P.cut1 R (F.collapse a) = 0 from ha) ⟨t.val,b.property⟩)

/-- Membership in (11.4) depends solely on the contracted label. -/
theorem scoped_edges (a : F.selection.C1) :
    a ∈ (layout e L).C1 F.selection (scope e L h S) ↔
      F.collapse a ∈ L.C1 R S := by
  rw [Layout.mem_C1, Layout.mem_C1]
  refine and_congr (F.fixed_edges L h a) ⟨?_, ?_⟩
  · intro ha b hb
    exact (F.collapse_keep a (remaining e L h b)).trans
      (ha (candidate e L h b) (mt (mem_scope e L h S b).mp hb))
  · intro ha b hb
    obtain ⟨t,rfl⟩ := (candidate e L h).surjective b
    exact (F.collapse_keep a (remaining e L h t)).symm.trans
      (ha t (mt (mem_scope e L h S t).mpr hb))

/-- The free component on the first edge is not restricted by S. -/
def edgeScope : (layout e L).C1 F.selection (scope e L h S) ≃+
    L.C1 R S × F.Mid :=
  restrictPair F.edgeEquiv _ _ (F.scoped_edges L h S)

end Factor

end SHIGURE.Ariadne.Subdivision
