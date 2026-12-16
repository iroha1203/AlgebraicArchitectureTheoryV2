import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionTransport
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural

/-! # Ordinary edges and invertible comparisons in Theorem 10.8

## Implementation notes

Form the functor category with the entire category of descent data
before taking its core. Reversing these operations would require every
edge of the local diagram to be an isomorphism. The functor on the
core below is exactly the one in Chapter 8.
-/

noncomputable section
namespace SHIGURE.DiagramDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J] {K : Type k} [Category.{l} K]
  (ι : K ⥤ J) (d : K ⥤ A) (R : A ⥤ B)

/-- Restrict vertices and ordinary edges, then retain all invertible comparisons. -/
abbrev diagrams (J : Type i) [Category.{j} J] (R : A ⥤ B) :=
  ((Functor.whiskeringRight J A B).obj R).core

/-- Ordinary diagram descent is obtained by postcomposition with the comparison. -/
theorem ordinary (J : Type i) [Category.{j} J] [R.IsEquivalence] :
    ((Functor.whiskeringRight J A B).obj R).IsEquivalence := by infer_instance

/-- Passing to the groupoids of all comparisons preserves the equivalence. -/
theorem effective (J : Type i) [Category.{j} J] [R.IsEquivalence] :
    (diagrams J R).IsEquivalence := by
  let P := (Functor.whiskeringRight J A B).obj R
  exact (inferInstance : P.asEquivalence.core.functor.IsEquivalence)

end SHIGURE.DiagramDescent
