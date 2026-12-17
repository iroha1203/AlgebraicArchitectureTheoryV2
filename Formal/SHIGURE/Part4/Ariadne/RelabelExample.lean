import Formal.SHIGURE.Part4.Ariadne.RelabelData
import Formal.SHIGURE.Part4.Ariadne.RenameExample
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # Testing the matched permission sets in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- Keep the first parallel loop fixed and the second a candidate. -/
theorem unchanged (g : G) : Marking (Rename.same g) layout layout where
  vertices _ := Iff.rfl
  edges _ := Iff.rfl
  candidates _ := Iff.rfl

/-- Forget the name of the candidate without changing the fixed loop. -/
def noCandidate : Layout CellExample.cells where
  P := layout.P
  candidates := ∅
  outside _ h := h.elim

/-- The same presentation comparison fails the marking test if
the second loop is reclassified as always allowed. -/
theorem changed (g : G) : ¬ Marking (Rename.same g) layout noCandidate := by
  intro D
  exact (D.candidates ⟨CellExample.vertex, CellExample.vertex, true⟩).mpr rfl

/-- The same comparison takes the permissive scope to one admitting
an actual repair, and the empty scope to one admitting none. -/
theorem scope_test (g : G) (hg : g ≠ 1) :
    Nonempty (Repair (frame g) layout (scope (unchanged g) Set.univ)) ∧
      IsEmpty (Repair (frame g) layout (scope (unchanged g) ∅)) :=
  ⟨⟨repair g⟩, no_repair g hg⟩

end SHIGURE.Ariadne.Relabel
