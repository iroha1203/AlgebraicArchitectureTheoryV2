import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivComponent

/-! # Why the other composite in Theorem 11.12 needs a natural isomorphism -/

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

/-- For a repair with nonzero first correction, contracting and
then taking the zero section changes the very object, even though
all its old vertex identifications can remain fixed. -/
theorem changed_object (A : Repair (F.frame H) (layout e L) (scope e L h S)) (ha : A.coord (first e) ≠ 0) :
    (F.insertZero L h S H).obj ((F.shrink L h S H).obj A) ≠ A ∧
      (F.restoreAt L h S H A).vertex Node.mid ≠ 0 := by
  refine ⟨fun j => ha ?_, (F.restoreAt_mid L h S H A).symm ▸ ha⟩
  exact (congrArg (fun b => b.coord (first e)) j.symm).trans
    (F.insertZero_coord L h S H _).1

end Factor

end SHIGURE.Ariadne.Subdivision
