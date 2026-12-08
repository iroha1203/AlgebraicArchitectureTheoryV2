import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentFixedProbeNames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndexedEndpointProbeEvaluation

/-! # Evaluate the original fixed identification on independently authored objects -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

/-- Read the given independent fixed mark after the entire original endpoint
identification. Both directions of the same full module isomorphism contribute
to the authored polynomial. Every native comparison preserves the labelled pin. -/
noncomputable def independentIndexedFixedProbeEvaluation
    {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    {T : Over (Spec (.of k))} {O : I → Type w}
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left))) (n : ℕ)
    (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.obj i)
    (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).rank i (name i) = n)
    {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
    (coeff : K →+* Γ(T.left, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j) :
    letI := independentMarkedGroupoid J read
    RecordEndpointFiber
      (markedIndexedEdgeReadout (ofIndependentDiagrams (alignment := same) read) J.theory
        (independentNamedPins J read) edge) side fixed ⥤ Discrete Γ(T.left, ⊤) :=
  letI := independentMarkedGroupoid J read
  let z := markedIndexedEndpointVertex edge side
  let observedName (i : I) : ((independentNamedPins J read).names n z).obj i :=
    independentFixedProbeName J read z (name i) (arity i)
  let observedNameAction {i j : I} (f : i ⟶ j) :
      ((independentNamedPins J read).names n z).map f (observedName i) = observedName j :=
    (independentFixedProbeName_map J read z f (name i) (arity i)).trans
      (independentFixedProbeName_congr J read z _ _ (nameAction f))
  indexedEndpointProbeEvaluation (ofIndependentDiagrams (alignment := same) read) J.theory
    (independentNamedPins J read) edge side fixed n observedName
    (fun D => independentFixedProbeName_full J read z D (name D.1) (arity D.1))
    forward reverse coeff polynomial observedNameAction

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
