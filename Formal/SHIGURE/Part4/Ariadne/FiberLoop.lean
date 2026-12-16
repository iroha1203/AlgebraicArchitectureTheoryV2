import Formal.SHIGURE.Part4.Ariadne.FiberInverse
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite
import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Formal.SHIGURE.Part4.Ariadne.SpaceTest

/-! # Vertex labels with fixed endpoints after elimination in Theorem 11.7

## Implementation notes

Use the face as one member and the whole presentation as the other.
All edges are shared. Even a vanishing edge displacement must leave
all the vertex labels available.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Fiber
universe u
variable (k : Type u) [Field k]

/-- The face is covered together with the whole presentation. -/
theorem face_cover :
    let U : Bool → Closed cells := fun i => if i then Closed.whole cells else boundary
    Closed.FiniteCover U ∧ Partition.external U {false} = Set.univ := by
  intro U
  refine ⟨⟨inferInstance, fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩,
    fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩⟩, ?_⟩
  exact Set.eq_univ_of_forall fun e =>
    (Partition.mem_external_singleton_iff U false e).mpr ⟨true, Ne.symm Bool.false_ne_true, trivial⟩

/-- Generate the section once for this member, independently of the vertex label. -/
def faceSection : Blocks.Section (k := k)
    (X := Partition.Private k freeLayout Set.univ boundary (selection (Multiplicative k)))
    (V := Space.C2 k freeLayout.P boundary (selection (Multiplicative k)))
    (actual k (scalar_linear k) freeLayout Set.univ boundary (frame (1 : Multiplicative k))
      (fun _ h => False.elim h)).D := by
  letI := scalar_finite k
  exact finiteSection k (scalar_linear k) freeLayout Set.univ boundary
    (frame (1 : Multiplicative k)) (fun _ h => False.elim h) CellExample.cells_isFinite

/-- The coordinate functor reads every translation, even at identical endpoints. -/
theorem face_label (a : k) :
    let F := forward k (scalar_linear k) freeLayout Set.univ boundary
      (frame (1 : Multiplicative k)) (fun _ h => False.elim h) (faceSection k)
    scalarLabel k vertex ((label (F.map (localShift (Multiplicative k)
      (Multiplicative.ofAdd a)))).val ⟨vertex, trivial⟩) = a := rfl

end SHIGURE.Ariadne.ReferenceExample
