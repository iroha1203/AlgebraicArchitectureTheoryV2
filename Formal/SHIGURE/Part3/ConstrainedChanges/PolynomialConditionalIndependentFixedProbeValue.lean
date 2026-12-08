import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentIndexedFixedProbeEvaluation

/-! # Compute the independent evaluator at an actually transported named pin -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
  {T : Over (Spec (.of k))} {O : I → Type w}
  (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
  (edge : S.Edge)
  (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left))) (n : ℕ)
  (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge .source)).labels.obj i)
  (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge .source)).rank i (name i) = n)
  {A B K : Type u} [CommRing K]
  (forward : ∀ s : fixed.of.base.obj.signature.SortType,
    A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
  (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
    B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
  (coeff : K →+* Γ(T.left, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
  (nameAction : ∀ {i j} (f : i ⟶ j),
    (originalFixedProbeLabels J (markedIndexedEndpointVertex edge .source)).labels.map f (name i) = name j)

local notation "N" => ofIndependentDiagrams (alignment := same) read
local notation "marks" => independentNamedPins J read
local notation "edgeMap" => markedIndexedEdgeReadout N J.theory marks edge

/-- The native evaluator's value is computed by the full pin actually obtained
using the forward arrow of the stored whole identification. The probe then
reads both this module map and its inverse. -/
theorem independentIndexedFixedProbeEvaluation_source_value :
    letI := independentMarkedGroupoid J read
    ∀ (x : RecordEndpointFiber edgeMap .source fixed)
      (point : PolynomialCandidateNativePins.FullPoints (Marked.freeModuleSheaf T.left n) fixed.of),
      (PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf T.left n)).map x.iso.hom.iso.hom
        ((marks).pin x.fst n edge.1
          (independentFixedProbeName J read edge.1 (name x.fst.1) (arity x.fst.1))) = point.val →
      ((independentIndexedFixedProbeEvaluation J read edge .source fixed n name arity
        forward reverse coeff polynomial nameAction).obj x).as =
        PolynomialCandidateNativePins.fullPinProbeValue forward reverse coeff polynomial point := by
  letI := independentMarkedGroupoid J read
  intro x point h
  let selected (i : I) := independentFixedProbeName J read edge.1 (name i) (arity i)
  let full (D : Σ i, O i) := independentFixedProbeName_full J read edge.1 D (name D.1) (arity D.1)
  let original := indexedEndpointFullPin N J.theory marks edge .source fixed n selected full x
  have original_eq : original = point := Subtype.ext h
  exact congrArg (PolynomialCandidateNativePins.fullPinProbeValue forward reverse coeff polynomial) original_eq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
