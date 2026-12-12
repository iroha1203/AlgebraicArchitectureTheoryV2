import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedStrictRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbeSchemeValue

/-! # Simultaneous tests and the affine value witness

## Implementation notes

Keep one fixed identification for the entire tuple. Scheme
points here present the allowed values. The other leg retains
the independent record and all its comparisons.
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
    (coeff : K →+* Γ(T.left, ⊤)) {q : ℕ} (polynomial : Fin q → MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j)
    {r s : ℕ} (equations : Fin r → MvPolynomial (Fin q) k)
    (units : Fin s → MvPolynomial (Fin q) k)

local notation "gate" => markedAtlasLocus J decl
local notation "ev" => framedSyntaxEquivalence J decl
local notation "probe" => gatedIndependentIndexedProbeVector J T gate edge side fixed n name arity
    forward reverse coeff polynomial nameAction

/-- Corollary 8.9. Simultaneously recover the solutions of the
finite equations and unit tests with a scheme point as witness. -/
def framedSchemeValueEquivalence :
    letI := independentLawfulGroupoid J T
    letI := SHIGURE.globalSectionsAlgebra T
    let edgeMap := gatedIndependentIndexedEdge J T gate edge
    let chart := polynomialValueWitnessChart equations units
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ probe)
        (PolynomialEvaluationChart.valueLocus equations units Γ(T.left, ⊤)) ≌
      CategoricalPullback probe
        (Discrete.functor (fun x : T ⟶ SHIGURE.specOver chart.CoordinateRing =>
          Discrete.mk (chart.schemePointEquiv T x).val)) := by
  letI := independentLawfulGroupoid J T
  letI := SHIGURE.globalSectionsAlgebra T
  exact (framedEndpointRecovery J T decl edge side fixed probe
    (PolynomialEvaluationChart.valueLocus equations units Γ(T.left, ⊤))).trans
      (gatedIndependentProbeSchemeValueEquivalence J T gate edge side fixed n name arity
        forward reverse coeff polynomial nameAction equations units).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
