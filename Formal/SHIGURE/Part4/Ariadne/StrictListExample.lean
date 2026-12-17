import Formal.SHIGURE.Part4.Ariadne.StrictListObjects
import Formal.SHIGURE.Part4.Ariadne.StrictListArrows
import Formal.SHIGURE.Part4.Ariadne.SharedTestPermission

/-! # Strict lists on the repeated two-loop presentation -/

namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory Assembly StrictList SharedTest
universe u
variable (k : Type u) [Field k] [DecidableEq k]

/-- Step 5. The same nonzero pair is listed at full scope and excluded
at empty scope. The mismatched pair is excluded even at full scope. -/
theorem listed_pair [Fintype ((repeatedChart k).Obj)]
    [Fintype (Edges (fun _ : Bool => repeatedChart k))]
    [Fintype (Candidates (fun _ : Bool => repeatedChart k))] :
    let C := fun _ : Bool => repeatedChart k
    let r := scalarRows k
    let a := fun _ : Bool => repeatPoint k 1
    a ∈ families C r Set.univ ∧ a ∉ families C r ∅ ∧
      loopPair k 1 0 ∉ families C r Set.univ := by
  intro C r a
  simp only [families, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  exact permission_test k

/-- Step 5. Distinct automorphisms with the same endpoints still
have to pass the independent vertex test on the two copies. -/
theorem listed_shift [∀ i, Fintype ((repeatGlue k 0).point i ⟶ (repeatGlue k 0).point i)]
    [Fintype (Vertices (fun _ : Bool => repeatedChart k))] (x y : k) :
    let C := fun _ : Bool => repeatedChart k
    let a := repeatGlue k 0
    (fun i => repeatShift k (if i then x else y)) ∈
      comparisons C (scalarRows k) a a ↔ x = y := by
  intro C a
  exact (mem_comparisons C (scalarRows k) (scalar_separates k) a a _).trans
    (repeat_match_iff k x y)

end SHIGURE.Ariadne.ReferenceExample
