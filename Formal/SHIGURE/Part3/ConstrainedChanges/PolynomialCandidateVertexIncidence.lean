import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedDiagrams
import Mathlib.Data.Finite.Sigma

/-! # The vertices and generators underlying the coordinate signature

Private labels have exactly one owner. Shared labels record a common
declaration and its occurrence at the vertices which actually include it.
Fixing a private coordinate chart or selecting a primitive of a fixed
partial signature is separate from this incidence data.
State components, frames and preservation obligations use dependent finite
index types constructed from these declarations.

## Implementation notes

Definitions 2.2 and 8.5 use the original vertex incidence and the full
support of each fixed primitive. The incidence proofs type every occurrence
of a primitive at its vertex. The fixed primitive mask carries a separate
closure proof that fixes all its input sorts and its output sort. Selecting
a fixed private chart restricts comparison matrices at that sort to the
identity. The identity rows for shared states and shared reference frames
come from shared ownership. A private chart retains its own reference
equations when its vertex carries a frame.

The enumeration uses dependent pairs of generators with source sorts and
fixed vertices with their sorts. An independently supplied table of state
components or frames would need a separate coverage condition. These index
types give each original occurrence its own label and let the typing proofs
determine its endpoints. Global sort and primitive labels number the images
of the respective declaration families `Σ v, Name v`: private names retain
their vertex tag, and occurrences of a declared common name share a label.
The image contains no labels for the empty family. Fixing coordinates or
coefficients is a selection among the numbered labels.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open CategoryTheory

/-- A private declaration belongs to its unique vertex. A shared declaration
occurs at one or more vertices of the original diagram. -/
inductive Ownership (V : Type)
  | privateAt (v : V)
  | shared (present : V → Prop) (occurs : ∃ v, present v)

/-- Test whether an original label occurs in the signature of the given vertex. -/
def Ownership.At {V : Type} : Ownership V → V → Prop
  | .privateAt v, w => w = v
  | .shared present _, w => present w

/-- Identify a label declared as common across its specified support. -/
def Ownership.Shared {V : Type} : Ownership V → Prop
  | .privateAt _ => False
  | .shared _ _ => True

/-- Every original declaration has a vertex occurrence. -/
theorem Ownership.exists_at {V : Type} (o : Ownership V) : ∃ v, o.At v := by
  cases o with
  | privateAt v => exact ⟨v, rfl⟩
  | shared _ occurs => exact occurs

/-- Read the support of a common declaration from vertex-local names.
The label map identifies appearances of the same common declaration.
A label of the resulting signature is supplied by an actual occurrence. -/
def Ownership.sharedOfOccurrences {V Label : Type} {Name : V → Type}
    (label : (Σ v, Name v) → Label) (occurrence : Σ v, Name v) : Ownership V :=
  .shared (fun v => ∃ n : Name v, label ⟨v, n⟩ = label occurrence)
    ⟨occurrence.1, occurrence.2, rfl⟩

/-- Finite original vertex signatures, the indexing generators and their
maps on sorts. Coordinate choices of Definition 8.5 and fixed partial
signatures of Definition 2.2 are recorded separately from vertex incidence. -/
structure VertexSignatures where
  vertexCount : ℕ
  carrierCount : ℕ
  /-- The vertex support of each original sort label. -/
  sortOwner : Fin carrierCount → Ownership (Fin vertexCount)
  rank : Fin carrierCount → ℕ
  primitiveCount : ℕ
  /-- The vertex support of each original primitive label. -/
  primitiveOwner : Fin primitiveCount → Ownership (Fin vertexCount)
  arity : Fin primitiveCount → ℕ
  input : (p : Fin primitiveCount) → Fin (arity p) → Fin carrierCount
  output : Fin primitiveCount → Fin carrierCount
  degree : Fin primitiveCount → ℕ
  /-- The quantity tag used by the scalar Law language and the native typing profile. -/
  kind : Fin primitiveCount → Bool
  inputAt : ∀ v p, (primitiveOwner p).At v → ∀ i, (sortOwner (input p i)).At v
  outputAt : ∀ v p, (primitiveOwner p).At v → (sortOwner (output p)).At v
  sharedInput : ∀ p, (primitiveOwner p).Shared → ∀ i, (sortOwner (input p i)).Shared
  sharedOutput : ∀ p, (primitiveOwner p).Shared → (sortOwner (output p)).Shared
  generatorCount : ℕ
  source : Fin generatorCount → Fin vertexCount
  target : Fin generatorCount → Fin vertexCount
  /-- The sort action of a generator on each sort occurring at its source. -/
  onSort : (g : Fin generatorCount) → {s // (sortOwner s).At (source g)} →
    {s // (sortOwner s).At (target g)}
  /-- A generator retains the label of each shared sort at its source. -/
  onShared : ∀ g s, (sortOwner s.val).Shared → (onSort g s).val = s.val
  /-- Vertices with reference coordinates and an identification frame for every sort. -/
  fixedVertex : Fin vertexCount → Prop
  /-- Original generators with designated reference maps between fixed vertices. -/
  fixedGenerator : Fin generatorCount → Prop
  fixedSource : ∀ g, fixedGenerator g → fixedVertex (source g)
  fixedTarget : ∀ g, fixedGenerator g → fixedVertex (target g)
  parameterCount : ℕ
  /-- Retained scalar parameters that occur as named constants at the vertex. -/
  parameterAt : Fin vertexCount → Fin parameterCount → Prop := fun _ _ => False
  /-- Individual charts whose comparison component must be the identity.
  This selection is available at both private and shared sort labels. -/
  coordinateFixed : Fin carrierCount → Prop := fun _ => False
  /-- Select the primitives with fixed coefficients. The closure proof fixes
  their input and output charts through shared ownership or `coordinateFixed`.
  The default selects the shared primitive labels. -/
  fixedPrimitives : {selected : Fin primitiveCount → Prop //
    ∀ p, selected p → (∀ i, (sortOwner (input p i)).Shared ∨ coordinateFixed (input p i)) ∧
      ((sortOwner (output p)).Shared ∨ coordinateFixed (output p))} :=
    ⟨fun p => (primitiveOwner p).Shared,
      fun p h => ⟨fun i => Or.inl (sharedInput p h i), Or.inl (sharedOutput p h)⟩⟩

namespace VertexSignatures
variable (V : VertexSignatures)

/-- Sort declarations occurring at a given original vertex. -/
abbrev SortAt (v : Fin V.vertexCount) := {s // (V.sortOwner s).At v}
/-- Primitive declarations occurring at a vertex, with input and output
sorts typed there by the incidence fields. -/
abbrev PrimitiveAt (v : Fin V.vertexCount) := {p // (V.primitiveOwner p).At v}
/-- Numbering the sort declarations creates no label without a source vertex.
The fibers of this projection are the original occurrences of each sort. -/
theorem sortOccurrences_surjective :
    Function.Surjective (fun i : Σ v : Fin V.vertexCount, V.SortAt v => i.2.val) := by
  intro s
  obtain ⟨v, hs⟩ := (V.sortOwner s).exists_at
  exact ⟨⟨v, ⟨s, hs⟩⟩, rfl⟩

/-- Numbering the primitive declarations creates no label without a source vertex. -/
theorem primitiveOccurrences_surjective :
    Function.Surjective (fun i : Σ v : Fin V.vertexCount, V.PrimitiveAt v => i.2.val) := by
  intro p
  obtain ⟨v, hp⟩ := (V.primitiveOwner p).exists_at
  exact ⟨⟨v, ⟨p, hp⟩⟩, rfl⟩

/-- Vertices carrying a reference realization. -/
abbrev FixedVertex := {v // V.fixedVertex v}
/-- Original state components, one for each generator and source sort. -/
abbrev StateIndex := Σ g : Fin V.generatorCount, V.SortAt (V.source g)
/-- Reference identifications, one per sort at each fixed vertex. -/
abbrev FrameIndex := Σ v : V.FixedVertex, V.SortAt v.val
/-- Preservation squares, one per primitive at the source of each generator. -/
abbrev PreservationIndex := Σ g : Fin V.generatorCount, V.PrimitiveAt (V.source g)
/-- Primitive reference values indexed by their occurrences at fixed vertices. -/
abbrev ReferenceIndex := Σ v : V.FixedVertex, V.PrimitiveAt v.val
/-- State components of fixed generators in the selected reference diagram. -/
abbrev FixedStateIndex := Σ g : {g // V.fixedGenerator g}, V.SortAt (V.source g.val)

/-- The coordinate signature is computed from the vertex signatures. Every
generator contributes one distinct state component for every source sort,
and every marked vertex contributes one distinct frame for every sort. -/
def signature : DiagramSignature where
  carrierCount := V.carrierCount
  rank := V.rank
  primitiveCount := V.primitiveCount
  arity := V.arity
  input := V.input
  output := V.output
  degree := V.degree
  fixedSort s := (V.sortOwner s).Shared ∨ V.coordinateFixed s
  fixedPrimitive := V.fixedPrimitives.val
  fixedPrimitive_input p h := (V.fixedPrimitives.property p h).1
  fixedPrimitive_output p h := (V.fixedPrimitives.property p h).2
  edgeCount := Nat.card V.StateIndex
  source e := ((Finite.equivFin V.StateIndex).symm e).2.val
  target e :=
    let i := (Finite.equivFin V.StateIndex).symm e
    (V.onSort i.1 i.2).val
  fixedCount := Nat.card V.FrameIndex
  fixedCarrier a := ((Finite.equivFin V.FrameIndex).symm a).2.val
  parameterCount := V.parameterCount

/-- A shared carrier retains the fixed-coordinate condition for scalar readings and comparisons. -/
theorem shared_is_fixed (s : Fin V.carrierCount) (h : (V.sortOwner s).Shared) :
    V.signature.fixedSort s :=
  Or.inl h

/-- An individually retained chart restricts each comparison to the identity at this sort. -/
theorem coordinate_is_fixed (s : Fin V.carrierCount) (h : V.coordinateFixed s) :
    V.signature.fixedSort s :=
  Or.inr h

/-- Number one original generator and source-sort occurrence as a coordinate edge. -/
def state (i : V.StateIndex) : Fin V.signature.edgeCount := Finite.equivFin _ i

/-- Read the original source sort from the numbered state component. -/
theorem state_source (i : V.StateIndex) : V.signature.source (V.state i) = i.2.val :=
  congrArg (fun j : V.StateIndex => j.2.val) ((Finite.equivFin V.StateIndex).symm_apply_apply i)

/-- Read the generator's assigned target sort from the numbered state component. -/
theorem state_target (i : V.StateIndex) : V.signature.target (V.state i) = (V.onSort i.1 i.2).val :=
  congrArg (fun j : V.StateIndex => (V.onSort j.1 j.2).val)
    ((Finite.equivFin V.StateIndex).symm_apply_apply i)

/-- Number a fixed-vertex identification while retaining its carrier type. -/
def frame (v : V.FixedVertex) (s : V.SortAt v.val) : FrameAt V.signature s.val :=
  ⟨Finite.equivFin V.FrameIndex ⟨v, s⟩, congrArg (fun j : V.FrameIndex => j.2.val)
    ((Finite.equivFin V.FrameIndex).symm_apply_apply ⟨v, s⟩)⟩

/-- The target signature language. Its only named operations are declared
primitives of this vertex, including its quantities. -/
inductive Term (v : Fin V.vertexCount) (k : Type u) {q : ℕ} (Γ : Fin q → V.SortAt v) :
    V.SortAt v → Type u
  | var (i : Fin q) : Term v k Γ (Γ i)
  | primitive (p : V.PrimitiveAt v)
      (args : ∀ i, Term v k Γ ⟨V.input p.val i, V.inputAt v p.val p.property i⟩) :
      Term v k Γ ⟨V.output p.val, V.outputAt v p.val p.property⟩
  | zero (s : V.SortAt v) : Term v k Γ s
  | add {s} (a b : Term v k Γ s) : Term v k Γ s
  | smul {s} (a : k) (t : Term v k Γ s) : Term v k Γ s

variable {V}

/-- Read the vertex term in the ambient typed signature, retaining each
original declaration and its argument and result sorts. -/
def Term.lower {v : Fin V.vertexCount} {k : Type u} {q : ℕ} {Γ : Fin q → V.SortAt v} :
    ∀ {s}, V.Term v k Γ s → V.signature.typedShape.Term k
      (fun i => V.signature.originalSort (Γ i).val) (V.signature.originalSort s.val)
  | _, .var i => .variable i
  | _, .primitive p args =>
      @SHIGURE.SemanticChanges.PolynomialChangeShape.Term.primitive V.signature.typedShape k q
        (fun i => V.signature.originalSort (Γ i).val) p.val (fun i => (args i).lower)
  | _, .zero s =>
      @SHIGURE.SemanticChanges.PolynomialChangeShape.Term.zero V.signature.typedShape k q
        (fun i => V.signature.originalSort (Γ i).val) (V.signature.originalSort s.val)
  | _, .add a b => .add a.lower b.lower
  | _, .smul a t => .smul a t.lower

variable (V)
/-- The sort of an argument of the original source primitive. -/
def sourceInput (i : V.PreservationIndex) (z : Fin (V.arity i.2.val)) : V.SortAt (V.source i.1) :=
  ⟨V.input i.2.val z, V.inputAt _ _ i.2.property z⟩
/-- The result sort of the original source primitive. -/
def sourceOutput (i : V.PreservationIndex) : V.SortAt (V.source i.1) :=
  ⟨V.output i.2.val, V.outputAt _ _ i.2.property⟩
/-- Target terms in the vector-term fragment used by the generic display.
Their contexts are determined by the selected generator's sort action. -/
abbrev Translation (k : Type u) :=
  (i : V.PreservationIndex) → V.Term (V.target i.1) k (fun z => V.onSort i.1 (V.sourceInput i z))
    (V.onSort i.1 (V.sourceOutput i))

/-- The single named edge for the indicated generator and original source sort. -/
def statePath (g : Fin V.generatorCount) (s : V.SortAt (V.source g)) :
    Quiver.Path (⟨V.signature.originalSort s.val⟩ : Vertex V.signature)
      ⟨V.signature.originalSort (V.onSort g s).val⟩ := by
  let e := V.state ⟨g, s⟩
  have p := Quiver.Hom.toPath (V := Vertex V.signature)
    (Edge.named (D := V.signature) (V.signature.typedArrowEquiv (.inl e)))
  simpa only [DiagramSignature.typedSource_numbered, DiagramSignature.typedTarget_numbered,
    DiagramSignature.typedSource, DiagramSignature.typedTarget, e, V.state_source, V.state_target] using p

/-- No list of preservation squares is supplied. Each source primitive of each
generator yields its square using that generator's very own sort components. -/
def preservation {k : Type u} (tr : V.Translation k) (i : V.PreservationIndex) :
    Preservation V.signature k where
  primitive := i.2.val
  targetInput z := ⟨V.signature.originalSort (V.onSort i.1 (V.sourceInput i z)).val⟩
  targetOutput := ⟨V.signature.originalSort (V.onSort i.1 (V.sourceOutput i)).val⟩
  inputPath z := V.statePath i.1 (V.sourceInput i z)
  outputPath := V.statePath i.1 (V.sourceOutput i)
  translated := (tr i).lower

end VertexSignatures
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
