import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairObjects

/-! # Lifting arrows between arbitrary subdivisions in Theorem 11.12 (§11.8)

## Implementation notes

The second coordinate of a vertex cochain is the displacement on
the first segment. Using just the transported source label would
force both endpoint repairs to have the same first correction.
Compute the displacement in solution coordinates, then realize
the translation on the actual operations by Theorem 11.5.
-/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Theorem 11.12. The scoped differential sends the difference
of the two first corrections to itself, so it lifts every old arrow.
These differences telescope under composition. -/
private def pairSplit :
    Repair H L S × Codiscrete F.Mid ⥤ Solution (F.frame H) (layout e L) (scope e L h S) where
  obj A := (F.solutionPair L h S H).symm (A.1.solve, A.2)
  map {A B} f := by
    refine ⟨(F.vertexScope L h S).symm (f.1.translate.b, B.2.as - A.2.as), ?_⟩
    change (F.edgeScope L h S).symm (B.1.solve.h, B.2.as) =
      (F.edgeScope L h S).symm (A.1.solve.h, A.2.as) +
        (layout e L).d0 F.selection (scope e L h S)
          ((F.vertexScope L h S).symm (f.1.translate.b, B.2.as - A.2.as))
    apply (F.edgeScope L h S).injective
    simp only [map_add, F.relative_d0, AddEquiv.apply_symm_apply]
    refine Prod.ext f.1.translate.target ?_
    change B.2.as = A.2.as + (B.2.as - A.2.as)
    rw [add_comm, sub_add_cancel]
  map_id A := by
    apply Translation.ext
    change (F.vertexScope L h S).symm (0, A.2.as - A.2.as) = 0
    rw [sub_self]
    exact map_zero (F.vertexScope L h S).symm
  map_comp {A B C} f g := by
    apply Translation.ext
    change (F.vertexScope L h S).symm ((f.1 ≫ g.1).translate.b, C.2.as - A.2.as) =
      (F.vertexScope L h S).symm (f.1.translate.b, B.2.as - A.2.as) +
        (F.vertexScope L h S).symm (g.1.translate.b, C.2.as - B.2.as)
    rw [← map_add]
    apply congrArg (F.vertexScope L h S).symm
    refine Prod.ext (Subtype.ext (Reident.vertex_comp f.1 g.1)) ?_
    change C.2.as - A.2.as = (B.2.as - A.2.as) + (C.2.as - B.2.as)
    rw [add_comm, sub_add_sub_cancel]

/-- The inverse functor of the product decomposition in Theorem 11.12.
Both segments are always allowed, so any first correction can be realized. -/
def pairBackward :
    Repair H L S × Codiscrete F.Mid ⥤ Repair (F.frame H) (layout e L) (scope e L h S) where
  obj := (F.repairPair L h S H).symm
  map f := ((F.pairSplit L h S H).map f).realize
  map_id A := (F.pairSplit L h S H ⋙ realizeFunctor _ _ _).map_id A
  map_comp f g := (F.pairSplit L h S H ⋙ realizeFunctor _ _ _).map_comp f g

variable {A B : Repair H L S × Codiscrete F.Mid}

/-- Theorem 11.12 API. The lift preserves each old vertical automorphism. -/
theorem pairBackward_app (f : A ⟶ B) (x : V) :
    ((F.pairBackward L h S H).map f).app (Node.old x) = f.1.app x := rfl

/-- Theorem 11.12 API. The new vertex label combines the first
correction difference with transport of the original source label. -/
theorem pairBackward_mid (f : A ⟶ B) :
    ((F.pairBackward L h S H).map f).vertex Node.mid =
      B.2.as - A.2.as + F.rhoLeft (f.1.vertex e.1) := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
