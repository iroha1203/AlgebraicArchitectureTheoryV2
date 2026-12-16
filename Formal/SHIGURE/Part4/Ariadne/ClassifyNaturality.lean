import Formal.SHIGURE.Part4.Ariadne.ClassifyTorsor
import Formal.SHIGURE.Part4.Ariadne.ClassifyRelax
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Naturality of the torsor of actual repairs in Theorem 11.5

## Implementation notes

The map on components is induced by the functor between actual
repairs. Its equivariance follows from the difference formula, so
no compatibility of chosen representatives is required.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Components
variable (H) (i : S ⊆ T)

/-- The map on actual isomorphism classes induced by the permission inclusion. -/
def relax : Components H L S → Components H L T :=
  Quotient.map (repairInclusion L H i).obj fun _ _ ⟨e⟩ =>
    ⟨(repairInclusion L H i).mapIso e⟩

/-- The original operations still represent the image component. -/
theorem relax_component (A : Repair H L S) :
    relax H i A.component = ((repairInclusion L H i).obj A).component := rfl

/-- The difference between two actual repairs maps to their new difference. -/
theorem diff_relax (a b : Components H L S) :
    diff (relax H i a) (relax H i b) = L.incH1 H i (diff a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro A B
  exact (L.incH1_class1 H i (A.difference B)).symm

/-- Equivariance under the map on degree-one cohomology. -/
theorem relax_shift (k : L.H1 S H) (a : Components H L S) :
    relax H i (shift k a) = shift (L.incH1 H i k) (relax H i a) := by
  apply (diff_bijective (relax H i a)).injective
  change diff _ _ = diff _ _
  rw [diff_relax, diff_shift, diff_shift]

/-- Identity inclusions fix every component. -/
theorem relax_refl (a : Components H L S) :
    relax H (Set.Subset.refl S) a = a := by
  exact Quotient.inductionOn a fun _ => rfl

/-- Inclusions compose on components, including when the source is empty. -/
theorem relax_trans {U : Set L.Candidate} (j : T ⊆ U) (a : Components H L S) :
    relax H j (relax H i a) = relax H (i.trans j) a := by
  exact Quotient.inductionOn a fun _ => rfl

end Components
end SHIGURE.Ariadne
