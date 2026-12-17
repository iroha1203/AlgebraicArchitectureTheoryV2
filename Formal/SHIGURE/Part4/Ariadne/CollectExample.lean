import Formal.SHIGURE.Part4.Ariadne.CollectData
import Formal.SHIGURE.Part4.Ariadne.UnifyTest

/-! # Finite recovery on repeated loop names in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory Quiver CellExample Assembly Unify Collect
universe u
variable (k : Type u) [Field k]

/-- Step 5. Search for the actual correction on one of the two loops.
An empty subfamily cannot supply any value, even the zero correction.
Either copy gives the same value as the global inverse in (11.8). -/
theorem read_loop (a : k) (b i : Bool) :
    let C := fun _ : Bool => repeatedChart k
    let inst : ∀ j, DecidablePred (· ∈ (C j).U.edges) := fun _ _ => isTrue trivial
    let v := fun j (d : (C j).U.edges) => ((C j).get.obj ((repeatGlue k a).point j)).solve.h.val d
    let F := recover C (repeated_external k) (repeated_cover k).1.2 Set.univ
    let A := (selection (Multiplicative k))
    let f := @Collect.read _ _ (fun d : Edge (Quiver.SingleObj Bool) => A.A d.2.1)
      (fun j => (C j).U.edges) inst v (loopName b)
    f [] = none ∧ f [i, !i] = some ((F.obj (repeatGlue k a)).coord (loopName b)) := by
  intro C inst v F A f
  refine ⟨rfl, @read_eq _ _ _ _ inst _ _ _ _ ⟨i, List.mem_cons_self .., trivial⟩ ?_⟩
  intro j hj
  have h := correction (C j) (F.obj (repeatGlue k a)) ⟨loopName b, hj⟩
  unfold F at h
  rw [project_recover] at h
  exact h

end SHIGURE.Ariadne.ReferenceExample
