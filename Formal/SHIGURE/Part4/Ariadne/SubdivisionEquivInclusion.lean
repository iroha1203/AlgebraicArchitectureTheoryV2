import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivComponent
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Permission inclusions for the subdivision equivalence (§11.8, Theorem 11.12)

Both segments are always allowed. Enlarging the set of permitted
candidates changes only the proofs of the permission constraints,
leaving all edge corrections and vertex labels unchanged.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) {S T : Set L.Candidate}
  (H : Frame K R) (i : S ⊆ T)

/-- Theorem 11.12. Contracting the two always allowed segments before
or after a permission increase gives the same repairs and arrows. -/
theorem shrink_inc :
    repairInclusion (layout e L) (F.frame H) (scope_mono e L h i) ⋙ F.shrink L h T H =
      F.shrink L h S H ⋙ repairInclusion L H i := rfl

/-- Theorem 11.12. The zero section uses the same first correction
and transported source labels at every larger permission set. -/
theorem insertZero_inc :
    repairInclusion L H i ⋙ F.insertZero L h T H =
      F.insertZero L h S H ⋙ repairInclusion (layout e L) (F.frame H) (scope_mono e L h i) := rfl

/-- Theorem 11.12. Inclusion preserves the entire reidentification
from the zero section, since its old components determine the new one. -/
theorem restoreAt_inc (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    (repairInclusion (layout e L) (F.frame H) (scope_mono e L h i)).map (F.restoreAt L h S H A) =
      F.restoreAt L h T H
        ((repairInclusion (layout e L) (F.frame H) (scope_mono e L h i)).obj A) := by
  apply F.old_ext L h T H
  intro x
  exact (F.restoreAt_old L h S H A x).trans (F.restoreAt_old L h T H
    ((repairInclusion (layout e L) (F.frame H) (scope_mono e L h i)).obj A) x).symm

end Factor

end SHIGURE.Ariadne.Subdivision
