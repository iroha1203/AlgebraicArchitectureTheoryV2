import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbeVector
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeValueWitness

/-! # Scheme-valued witnesses for the original independent conditional probe -/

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

variable {r s : ℕ}
    (equations : Fin r → MvPolynomial (Fin q) k) (units : Fin s → MvPolynomial (Fin q) k)

/-- The written scheme value conditions on the original tuple give the
same conditional groupoid of marked records and whole endpoint
identifications. Scheme points represent the allowed value witness.
The permitted record predicate `gate` is the admission input of Construction
8.8. The fixed name `name`, its tested rank `arity`, and its preservation
`nameAction` are the original scalar evaluator inputs reused at every coordinate. -/
noncomputable def gatedIndependentProbeSchemeValueEquivalence :=
  letI := independentLawfulGroupoid J T
  schemeValueConditionalEquivalence equations units T
    (gatedIndependentIndexedProbeVector J T gate edge side fixed n name arity
      forward reverse coeff polynomial nameAction)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
