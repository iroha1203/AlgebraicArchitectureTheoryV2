import Formal.SHIGURE.Part4.Ariadne.AssemblyData
import Formal.SHIGURE.Part4.Ariadne.GapExample
import Formal.SHIGURE.Part4.Ariadne.PartitionExample

/-! # Reading a candidate on the repeated whole cover of Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Assembly
universe u
variable (k : Type u) [Field k]

/-- The same local chart is used on both members of the repeated cover. -/
def repeatedChart : Chart k freeLayout (frame (1 : Multiplicative k)) where
  U := Closed.whole cells
  O := Set.univ
  lin := scalar_linear k
  fixed := fun _ h => False.elim h
  lift := by
    letI := scalar_finite k
    exact finiteSection k (scalar_linear k) freeLayout Set.univ (Closed.whole cells)
      (frame (1 : Multiplicative k)) (fun _ h => False.elim h) CellExample.cells_isFinite

/-- The two copies form a finite closed cover, with precisely the
outside edge names used to generate the repeated chart. -/
theorem repeated_cover :
    let U := fun _ : Bool => (repeatedChart k).U
    Closed.FiniteCover U ∧ ∀ i, Partition.external U {i} = (repeatedChart k).O := by
  intro U
  refine ⟨⟨inferInstance, fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩,
    fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩⟩, ?_⟩
  intro i
  apply Set.eq_univ_of_forall
  intro d
  exact (Partition.mem_external_singleton_iff U i d).mpr
    ⟨!i, by cases i <;> decide, trivial⟩

/-- Give both operations the same label in the actual group. -/
def repeatPoint (a : k) : (repeatedChart k).Obj :=
  (repeatedChart k).put.obj (constantLoops (Multiplicative.ofAdd a))

/-- Every candidate retains that label on the repeated cover. -/
theorem repeat_value (a : k) (d : Edge (Quiver.SingleObj Bool)) :
    (repeatedChart k).value (repeatPoint k a) ⟨d, trivial⟩ =
      coordinate d.2.1 (Multiplicative.ofAdd a) := by
  let A := constantLoops (Multiplicative.ofAdd a)
  have he := Partition.candidate_value k freeLayout Set.univ (Closed.whole cells) _
    (Space.correction k A) ⟨d, trivial⟩ trivial
  refine he.trans ?_
  change A.coord d = _
  apply (selection (Multiplicative k)).act_injective
  have h := A.coord_spec d
  change _ = _ * (1 : Vertical _ _)⁻¹ at h
  rw [inv_one, mul_one] at h
  exact congrArg arrow h

/-- A nonzero edge label needs permission even though the two operations agree. -/
theorem repeat_permission (a : k) (ha : a ≠ 0) :
    (repeatedChart k).Allowed Set.univ (repeatPoint k a) ∧
      ¬ (repeatedChart k).Allowed ∅ (repeatPoint k a) := by
  refine ⟨fun _ _ h => (h trivial).elim, fun h => ha ?_⟩
  have hb := h ⟨loopName false, trivial⟩ trivial (fun he => he)
  rw [repeat_value] at hb
  have hc := congrArg (scalarLabel k vertex) hb
  rw [map_zero] at hc
  exact hc

end SHIGURE.Ariadne.ReferenceExample
