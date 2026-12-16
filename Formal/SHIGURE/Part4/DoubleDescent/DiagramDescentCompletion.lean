import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentVertices
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentExchange

/-! # Effective descent for the completion groupoid of Definition 8.11

## Implementation notes

The given shape functor need not be full or even injective on objects.
The endpoint square uses the associator of functors from Chapter 8.
This retains the entire fixed natural isomorphism, including its inverse.
-/

noncomputable section
namespace SHIGURE.DiagramDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J] {K : Type k} [Category.{l} K]
  (ι : K ⥤ J) (d : K ⥤ A) (R : A ⥤ B)
variable [R.IsEquivalence]

/-- Theorem 10.8 for the actual Chapter 8 functor on all completions. -/
theorem completion : (diagramCompletionPostcompose ι d R).IsEquivalence := by
  letI := effective R J
  letI := effective R K
  exact MarkedDescent.isEquivalence (diagramPostcomposeRestrictionIso ι R)
    (Iso.refl (Core.mk (d ⋙ R)))

/-- Lift a local completion with precisely the prescribed vertex recoveries. -/
def recover (U : ∀ X, Lift R X) (X : DiagramCompletion ι (d ⋙ R)) :
    Lift (diagramCompletionPostcompose ι d R) X := by
  letI := effective R K
  exact MarkedDescent.recover (diagramPostcomposeRestrictionIso ι R)
    (Iso.refl (Core.mk (d ⋙ R))) X (liftDiagram U X.fst)

end SHIGURE.DiagramDescent
