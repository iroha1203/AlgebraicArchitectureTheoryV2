import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery

/-! # Generated expressions recover every fixed-endpoint solution

## Implementation notes

Choose either endpoint of an original generating arrow.
Evaluate the two directions of the transported named pin after
fixing that endpoint. Apply the actual equivalence of Theorem 8.6
to this particular admission locus.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))
    (decl : ∀ i, PolynomialCandidateIndependent.IndependentMarkedDiagram.OriginalExtraCoordinates (P i) T)
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)))
    (n : ℕ)
    (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.obj i)
    (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).rank i (name i) = n)
    {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
    (coeff : K →+* Γ(T.left, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j)
    (V : Set Γ(T.left, ⊤))

local notation "gate" => markedAtlasLocus J decl
local notation "ev" => framedSyntaxEquivalence J decl

/-- Corollary 8.9. The generated words recover every independent
solution of (8.1) for the given polynomial probe, with all comparisons. -/
def framedFixedProbeEquivalence :
    letI := independentLawfulGroupoid J T
    let edgeMap := gatedIndependentIndexedEdge J T gate edge
    let E := gatedIndependentIndexedProbe J T gate edge side fixed n name arity
      forward reverse coeff polynomial nameAction
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber E V := by
  letI := independentLawfulGroupoid J T
  exact framedEndpointRecovery J T decl edge side fixed
    (gatedIndependentIndexedProbe J T gate edge side fixed n name arity
      forward reverse coeff polynomial nameAction) V

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
