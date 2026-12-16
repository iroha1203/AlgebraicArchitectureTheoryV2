import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily
import Formal.SHIGURE.Part4.Ariadne.AssemblyExample

/-! # The same permission test need not give shared edge agreement -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Assembly
universe u
variable (k : Type u) [Field k]

/-- Repeat the entire presentation and use one scalar for each copy. -/
def loopPair (a b : k) (i : Bool) : (repeatedChart k).Obj :=
  repeatPoint k (if i then a else b)

/-- In the repeated whole cover the two entries agree exactly for equal labels. -/
theorem loopPair_iff (a b : k) :
    Agree (fun _ : Bool => repeatedChart k) (loopPair k a b) ↔ a = b := by
  constructor
  · intro h
    have eq := h true false (loopName false) trivial trivial
    change (repeatedChart k).value (repeatPoint k a) ⟨loopName false, trivial⟩ =
      (repeatedChart k).value (repeatPoint k b) ⟨loopName false, trivial⟩ at eq
    rw [repeat_value, repeat_value] at eq
    exact congrArg (scalarLabel k vertex) eq
  · rintro rfl i j d hi hj
    cases i <;> cases j <;> rfl

/-- The same local point gives compatible data with every candidate allowed. -/
def repeatGlue (a : k) : Glue (fun _ : Bool => repeatedChart k) Set.univ where
  point _ := repeatPoint k a
  allowed _ := fun _ _ h => (h trivial).elim
  agree _ _ _ _ _ := rfl

/-- Permission alone does not make a pair of local objects compatible. -/
theorem distinct_pair :
    (∀ i, (repeatedChart k).Allowed Set.univ (loopPair k 1 0 i)) ∧
      ¬ Agree (fun _ : Bool => repeatedChart k) (loopPair k 1 0) :=
  ⟨fun _ _ _ h => (h trivial).elim, mt (loopPair_iff k 1 0).mp one_ne_zero⟩

end SHIGURE.Ariadne.ReferenceExample
