import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndexedMarkedEdge

/-! # Transport an authored original name along the actual fixed endpoint -/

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

local notation "Pin" => PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf X n)
local notation "readEdge" => markedIndexedEdgeReadout N T marks edge
local notation "endpoint" => RecordEndpointFiber readEdge side fixed

/-- Read the original named module map through the complete stored
endpoint isomorphism, including the endpoint's quotient sort map. -/
noncomputable def indexedEndpointPinReadout :
    letI := markedGroupoid N T marks
    endpoint → PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf X n) fixed.of := by
  letI := markedGroupoid N T marks
  intro x
  cases side
  · exact (Pin).map x.iso.hom.iso.hom (marks.pin x.fst n edge.1 (name x.fst.1))
  · exact (Pin).map x.iso.hom.iso.hom (marks.pin x.fst n edge.2.1 (name x.fst.1))

/-- Combine the endpoint triangle and preservation of a named point to prove comparison invariance
of the Construction 8.8 readout. -/
private theorem pin_comp_fixed {C : Type*} [Category C] (P : C ⥤ Type u)
    {A B F : C} (a : A ⟶ F) (b : B ⟶ F) (c : A ⟶ B) (x : P.obj A) (y : P.obj B)
    (endpointCondition : c ≫ b = a) (pinCondition : P.map c x = y) :
    P.map a x = P.map b y := by
  rw [← endpointCondition, Functor.map_comp]
  exact congrArg (P.map b) pinCondition

/-- Comparison invariance follows from the selected name's original index
action, the same whole diagram's existing pin preservation, and the fixed
endpoint comparison equation. The native sort remains part of the readout. -/
theorem indexedEndpointPinReadout_eq
    (nameTransport : ∀ {i j} (f : i ⟶ j),
      (marks.names n (markedIndexedEndpointVertex edge side)).map f (name i) = name j) :
    letI := markedGroupoid N T marks
    ∀ {x y : endpoint} (f : x ⟶ y),
      indexedEndpointPinReadout N T marks edge side fixed n name x =
        indexedEndpointPinReadout N T marks edge side fixed n name y := by
  letI := markedGroupoid N T marks
  intro x y f
  have condition := endpointFiber_hom_condition (readEdge ⋙ side.functor _) fixed f
  have nativeCondition := congrArg (fun h => h.iso.hom) condition
  have pinCondition := f.fst.property n (markedIndexedEndpointVertex edge side) (name x.fst.1)
  rw [nameTransport f.fst.val.index] at pinCondition
  cases side <;> exact pin_comp_fixed Pin x.iso.hom.iso.hom y.iso.hom.iso.hom _ _ _
    nativeCondition pinCondition

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
