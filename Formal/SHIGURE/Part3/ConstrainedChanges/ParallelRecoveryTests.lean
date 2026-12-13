import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore

/-! # Recovery on the two parallel original generators

## Implementation notes

Use the integral nonlinear model and the same identity identifications
at its endpoints. Replacing the second collapse by the identity changes
its state component, while the endpoints and the first generator stay fixed.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open CategoryTheory PolynomialCandidateNativeDescentGate

/-- With both identifications trivial, the comparison reads equality. -/
private theorem readIdentity {Y : AlgebraicGeometry.Scheme.{0}}
    {U V : SemanticChanges.TotalCategory (sheafPolynomialDiagramSemantics Y)}
    (f g : U ⟶ V) :
    nativeWholeRecoveryFormula f g (Iso.refl _) (Iso.refl _) ↔ f = g := by
  simp only [nativeWholeRecoveryFormula, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The two integral collapses satisfy the whole native recovery square. -/
theorem parallelRecovery :
    nativeWholeRecoveryFormula (diagram.originalEdges.map leftGenerator)
      (diagram.originalEdges.map rightGenerator) (Iso.refl _) (Iso.refl _) := by
  exact (readIdentity _ _).mpr originalGenerators_equal

/-- Equality in the changed square would force the failed original named relation. -/
theorem changedParallel_not_recovery :
    ¬ nativeWholeRecoveryFormula (changedDiagram.originalEdges.map leftGenerator)
      (changedDiagram.originalEdges.map rightGenerator) (Iso.refl _) (Iso.refl _) := by
  intro square
  apply changedDiagram_not_originalRelations
  apply namedParallelPaths_of_equal_generators changedDiagram.originalEdges
  exact (readIdentity _ _).mp square

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
