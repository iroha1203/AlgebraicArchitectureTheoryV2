import Formal.SHIGURE.Part4.DoubleDescent.CopyReadFunctor
import Formal.SHIGURE.Part1.ContextExamples

/-! # The genuine collapse of the Chapter 3 carrier after copying -/

noncomputable section
namespace SHIGURE.CopyRead.Example
open AlgebraicGeometry CategoryTheory Chapter3.OmittedLaw

/-- The identity and the noninvertible collapse remain distinct on a copy
over a pointed base, and reading recovers the collapse itself. -/
theorem contrast {S : Scheme.{0}} (x : S) :
    atPoint x (lift S collapse) = collapse ∧
    lift S collapse ≠ lift S (𝟙 primitiveModel) := by
  refine ⟨atPoint_lift x collapse, fun h => collapse_ne_id ?_⟩
  exact (atPoint_lift x collapse).symm.trans
    ((congrArg (atPoint x) h).trans (atPoint_lift x _))

end SHIGURE.CopyRead.Example
