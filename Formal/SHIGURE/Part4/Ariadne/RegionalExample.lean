import Formal.SHIGURE.Part4.Ariadne.RegionalData
import Formal.SHIGURE.Part4.Ariadne.LocalRepairExample
import Formal.SHIGURE.Part4.Ariadne.PatchExample

/-! # The permission test distinguishes two proper regions in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Regional
universe u
variable {G : Type u} [CommGroup G]

/-- On the face, the second loop needs permission. On the first loop alone
the same repair is permitted even with no candidates enabled. -/
theorem regional_test (g : G) (hg : g ≠ 1) :
    Allowed layout Set.univ (facePlan g).realize ∧
      ¬ Allowed layout ∅ (facePlan g).realize ∧
      Allowed layout ∅ ((facePlan g).realize.restrict first_in_face) := by
  refine ⟨fun _ _ h => (h trivial).elim, ?_, ?_⟩
  · intro h
    apply facePlan_required g hg (facePlan g).realize
    funext e
    cases he : (e.2.2 : Bool) with
    | false => exact (facePlan g).realize.fixed e he
    | true => exact h ⟨e, he⟩ trivial (fun a => a)
  · intro d hd _
    exact ((facePlan g).realize.restrict first_in_face).fixed d.val hd

end SHIGURE.Ariadne.ReferenceExample
