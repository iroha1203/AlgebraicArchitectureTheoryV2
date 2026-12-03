import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedDiagrams
import Mathlib.Data.Finite.Sigma

/-! # The vertices and generators underlying the coordinate signature

Private labels have exactly one owner. Shared labels record a globally fixed
declaration and its occurrence at the vertices which actually include it.
State components, frames and preservation obligations use dependent finite
index types constructed from these declarations.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open CategoryTheory

/-- A private declaration belongs to its unique vertex. A shared declaration
has a specified support in the fixed partial signature. -/
inductive Ownership (V : Type)
  | privateAt (v : V)
  | shared (present : V → Prop)

def Ownership.At {V : Type} : Ownership V → V → Prop
  | .privateAt v, w => w = v
  | .shared present, w => present w

def Ownership.Shared {V : Type} : Ownership V → Prop
  | .privateAt _ => False
  | .shared _ => True

/-- Finite original vertex signatures, the indexing generators and their
maps on sorts. Every non-fixed sort and primitive belongs to one vertex. -/
structure VertexSignatures where
  vertexCount : ℕ
  carrierCount : ℕ
  sortOwner : Fin carrierCount → Ownership (Fin vertexCount)
  rank : Fin carrierCount → ℕ
  primitiveCount : ℕ
  primitiveOwner : Fin primitiveCount → Ownership (Fin vertexCount)
  arity : Fin primitiveCount → ℕ
  input : (p : Fin primitiveCount) → Fin (arity p) → Fin carrierCount
  output : Fin primitiveCount → Fin carrierCount
  degree : Fin primitiveCount → ℕ
  kind : Fin primitiveCount → Bool
  inputAt : ∀ v p, (primitiveOwner p).At v → ∀ i, (sortOwner (input p i)).At v
  outputAt : ∀ v p, (primitiveOwner p).At v → (sortOwner (output p)).At v
  sharedInput : ∀ p, (primitiveOwner p).Shared → ∀ i, (sortOwner (input p i)).Shared
  sharedOutput : ∀ p, (primitiveOwner p).Shared → (sortOwner (output p)).Shared
  generatorCount : ℕ
  source : Fin generatorCount → Fin vertexCount
  target : Fin generatorCount → Fin vertexCount
  onSort : (g : Fin generatorCount) → {s // (sortOwner s).At (source g)} →
    {s // (sortOwner s).At (target g)}
  onShared : ∀ g s, (sortOwner s.val).Shared → (onSort g s).val = s.val
  fixedVertex : Fin vertexCount → Prop
  fixedGenerator : Fin generatorCount → Prop
  fixedSource : ∀ g, fixedGenerator g → fixedVertex (source g)
  fixedTarget : ∀ g, fixedGenerator g → fixedVertex (target g)
  parameterCount : ℕ
  /-- Retained scalar parameters that occur as named constants at the vertex. -/
  parameterAt : Fin vertexCount → Fin parameterCount → Prop := fun _ _ => False

namespace VertexSignatures
variable (V : VertexSignatures)

abbrev SortAt (v : Fin V.vertexCount) := {s // (V.sortOwner s).At v}
abbrev PrimitiveAt (v : Fin V.vertexCount) := {p // (V.primitiveOwner p).At v}
abbrev FixedVertex := {v // V.fixedVertex v}
abbrev StateIndex := Σ g : Fin V.generatorCount, V.SortAt (V.source g)
abbrev FrameIndex := Σ v : V.FixedVertex, V.SortAt v.val
abbrev PreservationIndex := Σ g : Fin V.generatorCount, V.PrimitiveAt (V.source g)
abbrev ReferenceIndex := Σ v : V.FixedVertex, V.PrimitiveAt v.val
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
  fixedSort s := (V.sortOwner s).Shared
  fixedPrimitive p := (V.primitiveOwner p).Shared
  fixedPrimitive_input := V.sharedInput
  fixedPrimitive_output := V.sharedOutput
  edgeCount := Nat.card V.StateIndex
  source e := ((Finite.equivFin V.StateIndex).symm e).2.val
  target e :=
    let i := (Finite.equivFin V.StateIndex).symm e
    (V.onSort i.1 i.2).val
  fixedCount := Nat.card V.FrameIndex
  fixedCarrier a := ((Finite.equivFin V.FrameIndex).symm a).2.val
  parameterCount := V.parameterCount

def state (i : V.StateIndex) : Fin V.signature.edgeCount := Finite.equivFin _ i

theorem state_source (i : V.StateIndex) : V.signature.source (V.state i) = i.2.val :=
  congrArg (fun j : V.StateIndex => j.2.val) ((Finite.equivFin V.StateIndex).symm_apply_apply i)

theorem state_target (i : V.StateIndex) : V.signature.target (V.state i) = (V.onSort i.1 i.2).val :=
  congrArg (fun j : V.StateIndex => (V.onSort j.1 j.2).val)
    ((Finite.equivFin V.StateIndex).symm_apply_apply i)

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
def sourceInput (i : V.PreservationIndex) (z : Fin (V.arity i.2.val)) : V.SortAt (V.source i.1) :=
  ⟨V.input i.2.val z, V.inputAt _ _ i.2.property z⟩
def sourceOutput (i : V.PreservationIndex) : V.SortAt (V.source i.1) :=
  ⟨V.output i.2.val, V.outputAt _ _ i.2.property⟩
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
