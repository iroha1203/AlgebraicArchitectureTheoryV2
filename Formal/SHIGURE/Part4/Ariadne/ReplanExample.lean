import Formal.SHIGURE.Part4.Ariadne.ReplanDivide
import Formal.SHIGURE.Part4.Ariadne.ReplanData
import Formal.SHIGURE.Part4.Ariadne.PartitionTest

/-! # Recomputing the support of an actual loop in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Partition Replan
universe u
variable {k : Type u} [Field k]

/-- Step 5. The outside test on a repeated presentation changes when
the two children are combined. The first loop ceases to be shared. -/
theorem outside_test :
    let U := fun _ : Bool => Closed.whole cells
    let inst : ∀ i, DecidablePred (· ∈ (U i).edges) := fun _ _ => isTrue trivial
    @outside _ _ _ _ _ U {false} _ inst (loopName false) = true ∧
      @outside _ _ _ _ _ U Set.univ _ inst (loopName false) = false := by
  intro U inst
  simp only [outside, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨⟨true, Ne.symm Bool.false_ne_true, trivial⟩, fun ⟨i, hi, _⟩ => hi trivial⟩

variable [DecidablePred (· ∈ mixed.always)] [DecidablePred (· ∈ mixed.candidates)]
  [DecidablePred (· ∈ firstLoop.edges)]

/-- Step 5. Moving the first loop from the public to the private
support retains both values. The second loop remains a candidate. -/
theorem divide_labels (a b : k) :
    let z := fun x => (0 : (selection (Multiplicative k)).A x)
    let u := divide boundary firstLoop.edges z (fun _ => rfl) (twoValues a b)
    let v := divide boundary ∅ z (fun _ => rfl) (twoValues a b)
    scalarLabel k vertex (u.2.val.val ⟨loopName false, trivial⟩) = a ∧
      scalarLabel k vertex (v.1.val.val ⟨loopName false, trivial⟩) = a ∧
      scalarLabel k vertex (v.2.val.val ⟨loopName true, trivial⟩) = b := by
  dsimp only
  rw [divide_eq, divide_eq]
  exact ⟨shared_label a b, split_labels a b⟩

end SHIGURE.Ariadne.ReferenceExample
