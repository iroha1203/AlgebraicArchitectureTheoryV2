import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # The actual original nonlinear models and the parallel original generators -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

noncomputable abbrev P : PolynomialDiagramSpec ℤ := PolynomialCandidateNativeDescentGate.spec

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
