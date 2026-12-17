import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeTerms

/-! # All differential squares of the native splitting in Theorem 11.12 -/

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

/-- On the actual native complexes, the second coordinate is
carried identically from degree zero to one and disappears thereafter. -/
def coordinates : Split.Coordinates
    ((layout e L).scopedComplex (F.frame H) (scope e L h S))
    (L.scopedComplex H S) (Split.disk (ULift.{max u v s r t} F.Mid)) where
  read := F.readTerm L h S H
  step i z := by
    rw [Layout.scoped_d, Layout.scoped_d, Split.disk_d]
    match i with
    | 0 =>
      exact congrArg (fun p => (ULift.up p.1, ULift.up p.2)) (F.relative_d0 L h S z.down)
    | 1 =>
      apply Prod.ext
      · exact congrArg ULift.up ((F.faceScope L).symm_apply_eq.mpr
          (F.relative_d1 L h S z.down))
      · exact @Subsingleton.elim PUnit _ _ _
    | 2 =>
      apply Prod.ext
      · apply congrArg ULift.up
        apply (F.tripleScope L).symm_apply_eq.mpr
        exact ((congrArg ((layout e L).d2 F.selection)
          ((F.faceScope L).apply_symm_apply z.down)).symm.trans
            (F.relative_d2 L ((F.faceScope L).symm z.down)))
      · exact @Subsingleton.elim PUnit _ _ _
    | _ + 3 => exact @Subsingleton.elim (PUnit × PUnit) _ _ _

end Factor

end SHIGURE.Ariadne.Subdivision
