import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedSemantic
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareGlobal

/-! # Nonzero obstructions and nonexistence for the same family -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable {m : ℕ} [NeZero m]

/-- In either coefficient system, the computed value precludes zero.
The traversal of actual permutations gives a separate contradiction. -/
theorem nonzero_classes (hm : 2 ≤ m) :
    (Graph.localData (label m) cover).semanticLifts.specified ≠ 0 ∧
    (lifts m).specified ≠ 0 ∧ ¬Nonempty (graph.State (label m) Set.univ) := by
  letI : Fact (1 < m) := ⟨hm⟩
  have hn : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine ⟨fun h => hn ?_,fun h => hn ?_,impossible hm⟩
  · rw [← semantic_value m,h,map_zero]
  · rw [← equation_value m,h,map_zero]

end SHIGURE.Rotation.Square
