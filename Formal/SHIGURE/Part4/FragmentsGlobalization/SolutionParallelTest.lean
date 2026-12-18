import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionFinite
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Parallel compatibility tests in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits WalkingParallelPair
namespace Test

/-- Two incompatible requirements on the same bit. -/
def conflict : WalkingParallelPair ⥤ Type :=
  parallelPair (X := Unit) (Y := Bool) (fun _ => false)
    (fun _ => true)

/-- All its fibers are inhabited and finite. -/
theorem levels (j : WalkingParallelPair) :
    Nonempty (conflict.obj j) ∧ Finite (conflict.obj j) := by
  cases j
  · exact ⟨⟨()⟩,inferInstanceAs (Finite Unit)⟩
  · exact ⟨⟨false⟩,inferInstanceAs (Finite Bool)⟩

/-- No section can satisfy both arrows. -/
theorem impossible : ¬ conflict.sections.Nonempty := by
  rintro ⟨x,h⟩
  have a := h (show zero ⟶ one from WalkingParallelPairHom.left)
  have b := h (show zero ⟶ one from WalkingParallelPairHom.right)
  exact Bool.false_ne_true (a.trans b.symm)

/-- The missing hypothesis is precisely cofilteredness in this example. -/
theorem not_cofiltered : ¬ IsCofiltered WalkingParallelPair := by
  intro h
  haveI : ∀ j, Nonempty (conflict.obj j) := fun j => (levels j).1
  haveI : ∀ j, Finite (conflict.obj j) := fun j => (levels j).2
  exact impossible (compatible conflict)

end Test

end SHIGURE.Solutions
