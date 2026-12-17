import Formal.SHIGURE.Part4.Ariadne.SharedTestGlue
import Formal.SHIGURE.Part4.Ariadne.SharedTestExample

/-! # Two separate causes of rejection in Theorem 11.7, step 5 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open Assembly SharedTest CellExample
universe u
variable (k : Type u) [Field k] [DecidableEq k]
  [Fintype (Edges (fun _ : Bool => repeatedChart k))]
  [Fintype (Candidates (fun _ : Bool => repeatedChart k))]

/-- Theorem 11.7, step 5. The same generated data can be checked at
full and empty scope. Reject matching but forbidden values and also
permitted but mismatched values, for two distinct reasons. -/
theorem permission_test :
    let C := fun _ : Bool => repeatedChart k
    let r := scalarRows k
    let a := fun _ : Bool => repeatPoint k 1
    accept C r Set.univ a = true ∧ accept C r ∅ a = false ∧
      accept C r Set.univ (loopPair k 1 0) = false := by
  intro C r a
  have good := accept_iff C r (scalar_separates k)
  refine ⟨(good Set.univ a).mpr ⟨repeatGlue k 1, rfl⟩, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨g, hg⟩ := (good ∅ a).mp he
    have ha := g.allowed false
    rw [hg] at ha
    exact (repeat_permission k 1 one_ne_zero).2 ha
  · apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨g, hg⟩ := (good Set.univ _).mp he
    exact (distinct_pair k).2 (hg ▸ g.agree)

end SHIGURE.Ariadne.ReferenceExample
