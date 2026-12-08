import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndexedEndpointPinReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNativeFullPinProbe

/-! # The actual full pin common to original marked endpoint comparisons -/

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

/-- The original named full pin after the same whole fixed-endpoint
identification. Its inverse is the inverse of this actual module map. -/
noncomputable def indexedEndpointFullPin :
    letI := markedGroupoid N T marks
    endpoint → PolynomialCandidateNativePins.FullPoints (Marked.freeModuleSheaf X n) fixed.of := by
  letI := markedGroupoid N T marks
  intro x
  refine ⟨indexedEndpointPinReadout N T marks edge side fixed n name x, ?_⟩
  cases side
  · exact PolynomialCandidateNativePins.isIso_map_of_full x.iso.hom.iso
      (marks.pin x.fst n edge.1 (name x.fst.1)) (full x.fst)
  · exact PolynomialCandidateNativePins.isIso_map_of_full x.iso.hom.iso
      (marks.pin x.fst n edge.2.1 (name x.fst.1)) (full x.fst)

/-- Comparisons preserve the transported full pin, including its original sort.
The proof of invertibility is the property of that same arrow. -/
noncomputable def indexedEndpointFullPinFunctor
    (nameTransport : ∀ {i j} (f : i ⟶ j),
      (marks.names n (markedIndexedEndpointVertex edge side)).map f (name i) = name j) :
    letI := markedGroupoid N T marks
    endpoint ⥤ Discrete (PolynomialCandidateNativePins.FullPoints (Marked.freeModuleSheaf X n) fixed.of) := by
  letI := markedGroupoid N T marks
  let read : endpoint → PolynomialCandidateNativePins.FullPoints (Marked.freeModuleSheaf X n) fixed.of :=
    indexedEndpointFullPin N T marks edge side fixed n name full
  have preserves {x y : endpoint} (f : x ⟶ y) : read x = read y :=
    Subtype.ext (indexedEndpointPinReadout_eq N T marks edge side fixed n name nameTransport f)
  exact {
    obj := fun x => Discrete.mk (read x)
    map := fun f => eqToHom (congrArg Discrete.mk (preserves f))
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
