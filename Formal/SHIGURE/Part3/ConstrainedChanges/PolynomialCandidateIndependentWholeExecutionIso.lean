import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholePathRecovery

/-! # The actual original whole quotient execution after effective descent -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- Effective descent on the actual atlas returns the independently given
original Execution. The isomorphism is on the full original quotient,
with the original theory and names at every original object. -/
noncomputable def actualHomAtlas_executionIso :
    (A.actualHomAtlas cover).descendedDiagram (A.actualHomAtlas_laws cover law) ≅ A.originalExecution law :=
  Quotient.natIsoLift P.shape.NamedRelation (A.actualHomAtlas_pathsIso cover law)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
