import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivFunctors
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordOperation

/-! # Based holonomy of actual repairs in Theorem 11.12 (§11.8) -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y : V}

namespace Reident
variable {L : Layout K} {S : Set L.Candidate} {H : Frame K R}
  {A A' : Repair H L S} (f : Reident A A')

/-- Definition 11.4 API. Paste the edge squares of a reidentification
along a path, retaining just the components at its two endpoints. -/
theorem path_square (a : Path x y) :
    Operations.path A.op a ≫ arrow (f.app y) = arrow (f.app x) ≫ Operations.path A'.op a := by
  induction a with
  | nil => rw [Operations.path_nil, Operations.path_nil, Category.id_comp, Category.comp_id]
  | @cons y z a b ih =>
    rw [Operations.path_cons, Operations.path_cons, Category.assoc, f.square ⟨y, z, b⟩,
      ← Category.assoc, ih, Category.assoc]

/-- Theorem 11.12 API. Invert the source component of the path square.
For a loop the same vertical automorphism acts at both ends. -/
theorem path_conjugation (a : Path x y) :
    Operations.path A'.op a =
      arrow ((f.app x)⁻¹) ≫ Operations.path A.op a ≫ arrow (f.app y) := by
  change Operations.path A'.op a = (f.app x).val.inv ≫ Operations.path A.op a ≫ arrow (f.app y)
  rw [Iso.eq_inv_comp]
  exact (f.path_square a).symm

end Reident

namespace Subdivision.Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Theorem 11.12. The contraction at an always permitted edge
preserves actual composites along every substituted old path. -/
theorem shrink_path (A : Repair (F.frame H) (layout e L) (scope e L h S)) (a : Path x y) :
    Operations.path A.op ((insert e).path a) =
      Operations.path ((F.shrink L h S H).obj A).op a := by
  have hc : ((F.shrink L h S H).obj A).coord = F.collapse A.coord :=
    (F.pairForward_coord L h S H A).1
  rw [← A.adjusted_coord, ← ((F.shrink L h S H).obj A).adjusted_coord, hc]
  exact F.adjusted_eq A.coord a

/-- Theorem 11.12. Taking the zero first correction recovers the
original path operation for each actual repair in the given scope. -/
theorem insertZero_path (A : Repair H L S) (a : Path x y) :
    Operations.path ((F.insertZero L h S H).obj A).op ((insert e).path a) =
      Operations.path A.op a := by
  have hc : ((F.insertZero L h S H).obj A).coord = F.expand A.coord 0 :=
    F.pairBackward_coord L h S H A 0
  rw [← ((F.insertZero L h S H).obj A).adjusted_coord, ← A.adjusted_coord, hc]
  exact F.expanded_path A.coord 0 a

/-- Theorem 11.12. Contraction retains the basepoint identification
and carries the substituted loop to its conjugate by that very component. -/
theorem shrink_holonomy {A A' : Repair (F.frame H) (layout e L) (scope e L h S)}
    (f : A ⟶ A') (a : Path x x) :
    ((F.shrink L h S H).map f).app x = f.app (Node.old x) ∧
      Operations.path ((F.shrink L h S H).obj A').op a =
        arrow ((f.app (Node.old x))⁻¹) ≫ Operations.path A.op ((insert e).path a) ≫
          arrow (f.app (Node.old x)) :=
  ⟨F.pairForward_app L h S H f x,
    (F.shrink_path L h S H A' a).symm.trans (f.path_conjugation ((insert e).path a))⟩

/-- Theorem 11.12. The reverse functor preserves the same conjugation
at each old basepoint, independently of its new middle component. -/
theorem insertZero_holonomy {A A' : Repair H L S} (f : A ⟶ A') (a : Path x x) :
    ((F.insertZero L h S H).map f).app (Node.old x) = f.app x ∧
      Operations.path ((F.insertZero L h S H).obj A').op ((insert e).path a) =
        arrow ((f.app x)⁻¹) ≫ Operations.path A.op a ≫ arrow (f.app x) :=
  ⟨rfl, (F.insertZero_path L h S H A' a).trans (f.path_conjugation a)⟩

end Subdivision.Factor
end SHIGURE.Ariadne
