import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairLabels

/-! # The two prescribed functors in Theorem 11.12 -/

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

/-- The contraction forgets the free parameter and restricts
each automorphism family to the original vertices. -/
def shrink : Repair (F.frame H) (layout e L) (scope e L h S) ⥤
    Repair H L S :=
  F.pairForward L h S H ⋙ CategoryTheory.Prod.fst _ _

/-- Expand each old repair with first correction zero. -/
def insertZero : Repair H L S ⥤
    Repair (F.frame H) (layout e L) (scope e L h S) :=
  CategoryTheory.Prod.sectL _ (Codiscrete.mk (0 : F.Mid)) ⋙ F.pairBackward L h S H

/-- Expansion followed by contraction recovers the actual repair
and the morphisms without any further reidentification. -/
theorem insertZero_shrink : F.insertZero L h S H ⋙ F.shrink L h S H = 𝟭 _ :=
  congrArg (fun G => CategoryTheory.Prod.sectL (Repair H L S)
    (Codiscrete.mk (0 : F.Mid)) ⋙ G ⋙ CategoryTheory.Prod.fst _ _)
      (F.backward_forward L h S H)

/-- The zero section puts all the old correction on the second segment. -/
theorem insertZero_coord (A : Repair H L S) :
    let B := (F.insertZero L h S H).obj A
    B.coord (first e) = 0 ∧ B.coord (second e) = A.coord e := by
  have r := F.pairBackward_segments L h S H A 0
  dsimp only at r
  rw [map_zero, sub_zero] at r
  exact r

/-- The section transports the source label to the middle vertex. -/
theorem insertZero_vertex {A B : Repair H L S} (f : A ⟶ B) :
    ((F.insertZero L h S H).map f).vertex Node.mid = F.rhoLeft (f.vertex e.1) := by
  change (0 : F.Mid) - 0 + F.rhoLeft (f.vertex e.1) = _
  rw [sub_self, zero_add]

end Factor

end SHIGURE.Ariadne.Subdivision
