import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchEntry

/-! # Strict matching on two copies of a single vertex -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

namespace Test
open Cech

/-- The graph consisting of a single vertex. -/
def oneVertex : Graph Unit Empty := ⟨Empty.elim,Empty.elim⟩

/-- Two copies of the whole graph. -/
def copies (_ : Bool) : Set (Unit ⊕ Empty) := Set.univ

/-- Independent rotations on the two members. -/
def repeatState (x : Bool → rotations m) :
    oneVertex.Families (fun _ => (0 : ZMod m)) copies :=
  fun s => ⟨fun _ => x (s 0),fun e => nomatch e⟩

/-- Equal rotations agree on the actual common vertex. -/
theorem equal_copies (x : rotations m) :
    oneVertex.Agrees (fun _ => (0 : ZMod m)) (repeatState (fun _ => x)) := fun _ => rfl

/-- Choosing different rotations prevents strict matching. -/
theorem unequal_copies (x : Bool → rotations m) (h : x false ≠ x true) :
    ¬oneVertex.Agrees (fun _ => (0 : ZMod m)) (repeatState x) :=
  fun a => h (ordered_entry a (show false < true by decide) () trivial trivial)

end Test

end Graph
end SHIGURE.Rotation
