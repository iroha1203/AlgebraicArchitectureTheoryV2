import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDisk
import Mathlib.Algebra.Homology.Homotopy

/-! # §11.8. Contracting the extra summand in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split
open CategoryTheory CategoryTheory.Limits
universe a

variable (A : Type a) [AddCommGroup A]

/-- Reverse the identity differential from the first edge coordinate
to the displacement at the inserted vertex. -/
def contractComponent : ∀ i j, (disk A).X i ⟶ (disk A).X j
  | 1, 0 => 𝟙 (AddCommGrpCat.of A)
  | _, _ => 0

/-- Theorem 11.12. The identity of the extra two-term complex
is homotopic to zero, so its contribution to cohomology vanishes. -/
def contract : Homotopy (𝟙 (disk A)) 0 where
  hom := contractComponent A
  zero i j h := by
    rcases i with _ | _ | i <;> cases j <;> first | rfl | exact (h rfl).elim
  comm i := by
    rw [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    rcases i with _ | _ | i
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
        add_zero, disk_d A 0]
      exact (Category.id_comp (𝟙 (AddCommGrpCat.of A))).symm
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex
        (contractComponent A) 0, disk_d A 1, disk_d A 0,
        show arrow A 1 = 0 from rfl, zero_comp, zero_add (contractComponent A 1 0 ≫ arrow A 0)]
      exact (Category.id_comp (𝟙 (AddCommGrpCat.of A))).symm
    · apply AddCommGrpCat.ext
      intro x
      exact Subsingleton.elim (α := PUnit.{a+1}) _ _

end SHIGURE.Ariadne.Subdivision.Split
