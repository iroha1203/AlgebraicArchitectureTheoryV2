import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexIncidence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedIdentities

/-! # Structural equations from vertex and generator incidence -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open CategoryTheory MvPolynomial
open PolynomialDiagramSchema

variable (V : VertexSignatures) {k R : Type u} [CommRing k] [CommRing R]

/-- Reference operations are specified in their own coordinates. This family
also contains every primitive at an isolated fixed vertex. -/
abbrev ReferenceValues (k : Type u) [CommRing k] :=
  (i : V.ReferenceIndex) → Fin (V.rank (V.output i.2.val)) → MvPolynomial (V.signature.InputCoordinate i.2.val) k

/-- Reference linear map of every selected generator at every original source sort. -/
abbrev ReferenceArrows (k : Type u) :=
  (i : V.FixedStateIndex) → Matrix (Fin (V.rank (V.onSort i.1.val i.2).val)) (Fin (V.rank i.2.val)) k

/-- Attach the declared input and output frames to the reference polynomial of a primitive at a
vertex. -/
def referencePrimitive (value : V.ReferenceValues k) (i : V.ReferenceIndex) :
    FramedPrimitive V.signature k i.2.val where
  input a := V.frame i.1 ⟨_, V.inputAt _ _ i.2.property a⟩
  output := V.frame i.1 ⟨_, V.outputAt _ _ i.2.property⟩
  reference := value i

/-- Read a fixed state component as a fixed arrow with its prescribed reference in the source and
target frames. -/
def fixedArrow (ref : V.ReferenceArrows k) (i : V.FixedStateIndex) : FixedArrow V.signature k := by
  let g := i.1
  let s := i.2
  let z : V.StateIndex := ⟨g.val, s⟩
  refine ⟨V.state z, ?_, ?_, ?_⟩
  · rw [V.state_source]
    exact V.frame ⟨_, V.fixedSource _ g.property⟩ s
  · rw [V.state_target]
    exact V.frame ⟨_, V.fixedTarget _ g.property⟩ (V.onSort g.val s)
  · change Matrix (Fin (V.rank (V.signature.target (V.state z)))) (Fin (V.rank (V.signature.source (V.state z)))) k
    rw [V.state_source, V.state_target]
    exact ref i

/-- Enumerate the fixed state components and their reference arrows as a fixed diagram. -/
def fixedDiagram (ref : V.ReferenceArrows k) : FixedDiagram V.signature k :=
  ⟨Nat.card V.FixedStateIndex, fun n => V.fixedArrow ref ((Finite.equivFin V.FixedStateIndex).symm n)⟩

/-- The state indices whose source sort has shared ownership. -/
abbrev SharedStateIndex := {i : V.StateIndex // (V.sortOwner i.2.val).Shared}

/-- Read the state component of a shared sort, with fixedness and equality of its source and target
sorts. -/
def sharedState (i : V.SharedStateIndex) : SharedState V.signature where
  edge := V.state i.val
  fixed := by rw [V.state_source]; exact V.shared_is_fixed _ i.property
  same := by rw [V.state_target, V.state_source]; exact V.onShared _ _ i.property

/-- A reference frame at an occurrence of a shared carrier. An explicitly fixed
private chart restricts the comparison but does not identify two reference bases. -/
abbrev SharedFrameIndex :=
  {a : Fin V.signature.fixedCount // (V.sortOwner (V.signature.fixedCarrier a)).Shared}

/-- Convert a shared frame occurrence to the existing fixed-sort identity equation. -/
def sharedFrame (i : V.SharedFrameIndex) : SharedFrame V.signature :=
  ⟨i.val, V.shared_is_fixed _ i.property⟩

/-- Scalar output coordinates of all fixed-vertex operations, shared generator
components and shared frames, respectively. -/
abbrev RowIndex :=
  (Σ i : V.ReferenceIndex, Fin (V.rank (V.output i.2.val))) ⊕
    (Σ i : V.SharedStateIndex, Fin (V.signature.rank (V.signature.target (V.sharedState i).edge))) ⊕
    (Σ i : V.SharedFrameIndex, Fin (V.signature.rank (V.signature.fixedCarrier i.val)))

/-- Select the coordinate equation for a reference primitive, shared state component, or shared
frame according to the row index. -/
def row (value : V.ReferenceValues k) : V.RowIndex → ScalarEquation V.signature k
  | .inl ⟨i,j⟩ => (V.referencePrimitive value i).equation j
  | .inr (.inl ⟨i,j⟩) => (V.sharedState i).equation j
  | .inr (.inr ⟨i,j⟩) => SharedFrame.equation (V.sharedFrame i) j

/-- The three original, basis-independent requirements on the natural maps. -/
def FrameAndShared (value : V.ReferenceValues k) (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  (∀ i, (V.referencePrimitive value i).Holds c A) ∧
    (∀ i, (V.sharedState i).Holds A) ∧ ∀ i : V.SharedFrameIndex, SharedFrame.Holds (V.sharedFrame i) A

/-- The generated rows hold exactly when the framed reference equations and the shared state and
frame identities hold. -/
theorem rows_iff (value : V.ReferenceValues k) (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ i, (V.row value i).Holds c A) ↔ V.FrameAndShared value c A := by
  constructor
  · intro h
    exact ⟨fun i => ((V.referencePrimitive value i).equations_iff c A).mp (fun j => h (.inl ⟨i,j⟩)),
      fun i => ((V.sharedState i).equations_iff c A).mp (fun j => h (.inr (.inl ⟨i,j⟩))),
      fun i => (SharedFrame.equations_iff (V.sharedFrame i) c A).mp (fun j => h (.inr (.inr ⟨i,j⟩)))⟩
  · rintro ⟨hr,hs,hf⟩ (⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩)
    · exact ((V.referencePrimitive value i).equations_iff c A).mpr (hr i) j
    · exact ((V.sharedState i).equations_iff c A).mpr (hs i) j
    · exact (SharedFrame.equations_iff (V.sharedFrame i) c A).mpr (hf i) j

/-- The framed reference equations and shared identities are transported by a semantic comparison. -/
theorem frameAndShared_of_comparison (value : V.ReferenceValues k) (c : k →+* R)
    {A B : SemanticData V.signature R} (g : SemanticComparison A B) (h : V.FrameAndShared value c A) :
    V.FrameAndShared value c B :=
  ⟨fun i => (V.referencePrimitive value i).reflect c g.symm (h.1 i),
    fun i => (V.sharedState i).reflect g.symm (h.2.1 i),
    fun i => SharedFrame.reflect (V.sharedFrame i) g.symm (h.2.2 i)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
