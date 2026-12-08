import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentFixedProbeNames

/-! # Readback of a selected original fixed pin -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
  {T : Over (Spec (.of k))} {O : I → Type w}
  (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
  (v : S.Vertex)

/-- Reading the fixed alternative at its original rank returns the literal
pin of the independent record. -/
theorem independentFixedProbeName_pin (D : Σ i, O i)
    (p : (originalFixedProbeLabels J v).labels.obj D.1) :
    (independentNamedPins J read).pin D ((originalFixedProbeLabels J v).rank D.1 p) v
      (independentFixedProbeName J read v p rfl) =
    independentFixedPin (same D.1) (read D.1 D.2).val (read D.1 D.2).property v p :=
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
