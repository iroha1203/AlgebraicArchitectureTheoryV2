import Formal.SHIGURE.Part4.Ariadne.PathScopeArrows
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference

/-! # Classifying path comparisons in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory
variable (S : Set design.Candidate) (a b : Repairs S)

/-- The first shift determines the shared vertex translation. -/
theorem hom_unique : Subsingleton (a ⟶ b) := by
  constructor
  intro f g
  apply (moves S a b).injective
  apply Subtype.ext
  exact add_left_cancel ((moves S a b f).property.1.symm.trans (moves S a b g).property.1)

/-- The automorphism group is trivial in every scope. -/
def autUnique : Unique (Aut a) where
  default := 1
  uniq f := Aut.ext ((hom_unique S a a).allEq f.hom _)

/-- The invariant of a path is the sum of the two shifts. -/
def total : F := (pairs S a).val.1 + (pairs S a).val.2

/-- Equality of the sums is sufficient even under a scope restriction:
the difference of two allowed rows realizes the required arrow. -/
theorem same_total : Nonempty (a ⟶ b) ↔ total S a = total S b := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨t,h,g⟩ := moves S a b f
    unfold total
    rw [h,g]
    abel
  · intro e
    unfold total at e
    refine ⟨(moves S a b).symm ⟨(pairs S b).val.1 - (pairs S a).val.1, ?_, ?_⟩⟩
    · abel
    · exact add_left_cancel (e.symm.trans (by abel))

end SHIGURE.Ariadne.TwoStep
