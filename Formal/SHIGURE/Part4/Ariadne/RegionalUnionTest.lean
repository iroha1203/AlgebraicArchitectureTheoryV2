import Formal.SHIGURE.Part4.Ariadne.RegionalGluing
import Formal.SHIGURE.Part4.Ariadne.RegionalTest
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Unique assembly despite an empty global repair groupoid -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Regional
universe u
variable {G : Type u} [CommGroup G]

/-- Both children retain exactly the first loop and omit the face. -/
theorem first_union : Closed.union (fun _ : Bool => firstLoop) = firstLoop := by
  apply Closed.ext <;> simp only [Closed.union, Set.iUnion_const]

/-- Both occurrences can be reassembled at empty permissions even though
the original presentation has no repair with those permissions. -/
theorem proper_union (g : G) (hg : g ≠ 1) :
    (∃! A : LocalRepair (frame g) layout.P firstLoop, Allowed layout ∅ A ∧
      ∀ i : Bool, A.restrict (inside _ first_union i) =
        (facePlan g).realize.restrict first_in_face) ∧
      IsEmpty (Repair (frame g) layout ∅) := by
  refine ⟨glue_allowed (L := layout) (H := frame g) _ first_union ∅
    (fun _ => (facePlan g).realize.restrict first_in_face)
    (fun _ => (regional_test g hg).2.2) ?_, no_repair g hg⟩
  intro i j e hi hj
  rfl

end SHIGURE.Ariadne.ReferenceExample
