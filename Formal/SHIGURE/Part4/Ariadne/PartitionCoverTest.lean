import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Formal.SHIGURE.Part4.Ariadne.PartitionTest

/-! # Computing the external edges of two actual finite covers -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Partition
universe u
variable {k : Type u} [Field k]

/-- The whole presentation includes the three-cell. No other member sees either loop. -/
theorem single_cover_values (a b : k) :
    let U := fun _ : Unit => Closed.whole cells
    let O := external U {()}
    let p := Partition.split k mixed O (U ()) _ (twoValues a b)
    Closed.FiniteCover U ∧ O = ∅ ∧ loopName false ∈ internalEdges mixed O ∧
      scalarLabel k vertex (p.1.val.val ⟨loopName false, trivial⟩) = a ∧
      scalarLabel k vertex (p.2.val.val ⟨loopName true, trivial⟩) = b := by
  intro U O
  have h : O = ∅ := by
    ext e
    rw [mem_external_singleton_iff]
    exact ⟨fun ⟨j, h, _⟩ => (h (Subsingleton.elim _ _)).elim, fun h => h.elim⟩
  refine ⟨⟨inferInstance, fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
    fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩, h, ?_⟩
  rw [h]
  exact ⟨mixed_split.1, split_labels a b⟩

/-- Adding the first loop as a second closed member makes it visible in the first. -/
theorem double_cover_values (a b : k) :
    let U : Bool → Closed cells := fun i => if i then firstLoop else Closed.whole cells
    let O := external U {false}
    let p := Partition.split k mixed O (U false) _ (twoValues a b)
    Closed.FiniteCover U ∧ O = firstLoop.edges ∧ loopName false ∈ publicEdges mixed O ∧
      loopName false ∉ internalEdges mixed O ∧
      scalarLabel k vertex (p.2.val.val ⟨loopName false, trivial⟩) = a := by
  intro U O
  have h : O = firstLoop.edges := by
    ext e
    rw [mem_external_singleton_iff]
    constructor
    · rintro ⟨j, hj, he⟩
      cases j
      · exact (hj rfl).elim
      · exact he
    · exact fun he => ⟨true, Ne.symm Bool.false_ne_true, he⟩
  refine ⟨⟨inferInstance, fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩,
    fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩⟩, h, ?_⟩
  rw [h]
  exact ⟨mixed_shared.1, mixed_shared.2, shared_label a b⟩

end SHIGURE.Ariadne.ReferenceExample
