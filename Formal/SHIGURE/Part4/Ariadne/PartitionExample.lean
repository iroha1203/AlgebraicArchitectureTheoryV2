import Formal.SHIGURE.Part4.Ariadne.PartitionData
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample
import Formal.SHIGURE.Part4.Ariadne.SpaceExample

/-! # Two parallel loops with different visibility in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Partition

/-- Only the second loop is a candidate, but neither one is fixed. -/
def mixed : Layout cells where
  P := freeLayout.P
  candidates := layout.candidates
  outside _ _ h := False.elim h

/-- The two names have the same endpoints and distinct uses. -/
def loopName (b : Bool) : Edge (Quiver.SingleObj Bool) := ⟨vertex, vertex, b⟩

/-- An unshared candidate stays public while an unshared always allowed edge is internal. -/
theorem mixed_split :
    loopName false ∈ internalEdges mixed ∅ ∧ loopName true ∈ publicEdges mixed ∅ :=
  ⟨⟨⟨fun h => h, fun h => Bool.false_ne_true h⟩, fun h => h⟩, .inl rfl⟩

/-- If the first loop also occurs outside, its name must remain visible. -/
theorem mixed_shared :
    loopName false ∈ publicEdges mixed firstLoop.edges ∧
      loopName false ∉ internalEdges mixed firstLoop.edges :=
  ⟨.inr ⟨mixed_split.1.1, rfl⟩, fun h => h.2 rfl⟩

/-- Changing the first loop to a fixed edge removes it from both lists. -/
theorem fixed_omitted (O : Set (Edge (Quiver.SingleObj Bool))) :
    loopName false ∉ internalEdges layout O ∧ loopName false ∉ publicEdges layout O := by
  have h := mt (classified layout O (loopName false)).mpr (fun t => t rfl)
  exact not_or.mp h

end SHIGURE.Ariadne.ReferenceExample
