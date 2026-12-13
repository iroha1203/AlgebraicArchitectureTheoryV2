import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentExamples

/-! # The actual original nonlinear models and the parallel original generators -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- This instance of Definition 8.5 uses quadratic models over ℤ and two parallel generators
identified by a named relation to test path recovery in Theorem 8.6. -/
noncomputable abbrev P : PolynomialDiagramSpec ℤ := PolynomialCandidateNativeDescentGate.spec

/-- For the descent example of Theorem 8.6, the identity test over `Spec ℤ` gives the base on
which both global vertex models are defined. -/
noncomputable abbrev integral : Over (Spec (.of ℤ)) := Over.mk (𝟙 _)

/-- Both separately named vertices carry the original nonlinear
integral sheaf model. -/
noncomputable def vertex (v : P.shape.Vertex) :
    SheafPolynomialModel integral.left (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  SheafPolynomialTwoThreeDescentExamples.globalModel

/-- Each original generator is the primitive-preserving integral
collapse with noninvertible state map. -/
noncomputable def generator (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (vertex e.1) (vertex e.2.1) :=
  SheafPolynomialTwoThreeDescentExamples.globalCollapse.toIdentityChange

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
