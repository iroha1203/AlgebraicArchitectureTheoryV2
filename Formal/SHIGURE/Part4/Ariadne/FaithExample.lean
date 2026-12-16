import Formal.SHIGURE.Part4.Ariadne.FaithData
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # A collapsed loop need not be respected by the fixed diagram -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory ConstrainedChanges FixedShape
universe u
variable (G : Type u) [CommGroup G]

/-- An actual compatible diagram and its completion. -/
def trivialCompletion : DiagramCompletion (p G) (p G) :=
  diagramCompletionObj _ _ (𝟭 _) (Functor.rightUnitor _)

/-- The constant diagram descends through its own image. -/
theorem compatible : Compatible (p G) (p G) := fun _ _ _ _ h => h

/-- The descended diagram recovers every loop value. -/
theorem descended :
    CategoryTheory.Quotient.functor (p G).homRel ⋙ reference (p G) (p G) (compatible G) =
      p G := reference_spec _ _ _

/-- Keeping a nonidentity loop while the shape kills it obstructs descent. -/
theorem incompatible (g : G) (h : g ≠ 1) : ¬ Compatible (p G) (𝟭 _) := by
  intro k
  exact h (k (SingleObj.star G) (SingleObj.star G) g (1 : G) rfl)

end SHIGURE.Ariadne.ReferenceExample
