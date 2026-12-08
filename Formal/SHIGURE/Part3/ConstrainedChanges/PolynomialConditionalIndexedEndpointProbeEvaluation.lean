import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndexedEndpointFullPin

/-! # Polynomial evaluation from the same transported full original pin -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialRealizations RealizationFamilies

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}} {O : I → Type w}
    (N : Diagrams (X := X) (same := same) O) (T : OriginalTheoryIndex P Q same)
    (marks : NamedPins N) (edge : Q.Edge) (side : EndpointChoice)

variable (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics X))) (n : ℕ)
    (name : ∀ i, (marks.names n (markedIndexedEndpointVertex edge side)).obj i)

local notation "readEdge" => markedIndexedEdgeReadout N T marks edge
local notation "endpoint" => RecordEndpointFiber readEdge side fixed

variable (full : ∀ D, IsIso (marks.pin D n (markedIndexedEndpointVertex edge side) (name D.1)).2)

variable {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf X n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf X n))
    (coeff : K →+* Γ(X, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)

/-- Evaluate the actual forward and inverse of the transported original full
pin. The same whole marked comparison preserves the input to evaluation. -/
noncomputable def indexedEndpointProbeEvaluation
    (nameTransport : ∀ {i j} (f : i ⟶ j),
      (marks.names n (markedIndexedEndpointVertex edge side)).map f (name i) = name j) :
    letI := markedGroupoid N T marks
    endpoint ⥤ Discrete Γ(X, ⊤) :=
  letI := markedGroupoid N T marks
  indexedEndpointFullPinFunctor N T marks edge side fixed n name full nameTransport ⋙
    Discrete.functor (fun p => Discrete.mk
      (PolynomialCandidateNativePins.fullPinProbeValue forward reverse coeff polynomial p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
