import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDiscreteEvaluationTuple

/-! # A finite tuple of authored polynomials on the same admitted fixed endpoint -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k))) (gate : IndependentLawfulGate J T)
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left))) (n : ℕ)
    (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.obj i)
    (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).rank i (name i) = n)
    {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
    (coeff : K →+* Γ(T.left, ⊤)) {q : ℕ} (polynomial : Fin q → MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j)

/-- Read every written polynomial through the same original marked
record and whole identification. The tuple uses the original comparison
for each scalar entry. -/
noncomputable def gatedIndependentIndexedProbeVector :=
  letI := independentLawfulGroupoid J T
  discreteEvaluationTuple (fun j : Fin q =>
    gatedIndependentIndexedProbe J T gate edge side fixed n name arity
      forward reverse coeff (polynomial j) nameAction)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
