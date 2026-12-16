import Formal.SHIGURE.Part4.Ariadne.VisibleData
import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest

/-! # The two public tests on a repeated finite cover -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Visible
universe u
variable (k : Type u) [Field k]

/-- Even if all permissions are granted, assigning different public values
to the two members does not give a global datum. -/
theorem prescribed_iff (a b : k) :
    (∃ d : Data (fun _ : Bool => repeatedChart k) Set.univ,
      ∀ i, d.z i = (loopPair k a b i).point.1) ↔ a = b := by
  constructor
  · rintro ⟨d, h⟩
    apply (loopPair_iff k a b).mp
    intro i j e hi hj
    have he := d.shared i j e hi hj
    rw [h, h] at he
    exact he
  · rintro rfl
    exact ⟨(Visible.split _ _ (repeatGlue k a)).1, fun i => by cases i <;> rfl⟩

/-- The same nonzero assignment passes the sharing test and fails the
permission test when the permission set is empty. -/
theorem no_permission :
    (∃ d : Data (fun _ : Bool => repeatedChart k) Set.univ,
      ∀ i, d.z i = (repeatPoint k 1).point.1) ∧
    ¬ (∃ d : Data (fun _ : Bool => repeatedChart k) ∅,
      ∀ i, d.z i = (repeatPoint k 1).point.1) := by
  refine ⟨⟨(Visible.split _ _ (repeatGlue k 1)).1, fun _ => rfl⟩, ?_⟩
  rintro ⟨d, h⟩
  apply (repeat_permission k 1 one_ne_zero).2
  intro e he hn
  have hz := d.zero true e he hn
  rw [h] at hz
  exact hz

end SHIGURE.Ariadne.ReferenceExample
