import Formal.SHIGURE.Part4.Ariadne.UnifyExample
import Formal.SHIGURE.Part4.Ariadne.UnifyGenerated
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Recovering the two actual operations from both members of a cover -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Assembly Unify
universe u
variable (k : Type u) [Field k]

/-- Both named operations and their candidate values survive global recovery. -/
theorem repeated_result (a : k) (b : Bool) :
    let F := recover (fun _ : Bool => repeatedChart k) (repeated_external k)
      (repeated_cover k).1.2 Set.univ
    let A := F.obj (repeatGlue k a)
    scalarLabel k vertex (A.coord (loopName b)) = a ∧
      A.op (loopName b) = (constantLoops (Multiplicative.ofAdd a)).op (loopName b) := by
  intro F A
  constructor
  · have he := recover_candidate _ (repeated_external k) (repeated_cover k).1.2
      (repeatGlue k a) true ⟨loopName b, trivial⟩ trivial
    exact congrArg (scalarLabel k vertex) (he.trans (repeat_value k a (loopName b)))
  · have he := recover_operation _ (repeated_external k) (repeated_cover k).1.2
      (repeatGlue k a) false ⟨loopName b, trivial⟩
    refine he.trans ?_
    exact congrArg (fun A => A.op (loopName b))
      ((repeatedChart k).get_put (constantLoops (Multiplicative.ofAdd a)))

end SHIGURE.Ariadne.ReferenceExample
