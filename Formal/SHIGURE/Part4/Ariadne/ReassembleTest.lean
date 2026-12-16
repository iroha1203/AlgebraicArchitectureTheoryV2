import Formal.SHIGURE.Part4.Ariadne.ReassembleExample
import Formal.SHIGURE.Part4.Ariadne.ReassembleCoordinates
import Formal.SHIGURE.Part4.Ariadne.ReassembleRegion
import Formal.SHIGURE.Part4.Ariadne.ReassembleScope

/-! # Recovering a formerly shared edge from just the private entry -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Reassemble
universe u
variable (k : Type u) [Field k]

/-- Project a permitted common value to the children, then reassemble. -/
def joinedPoint (a : k) : (hiddenChart k).Obj :=
  let C := fun _ : Bool => exposedChart k
  let out : ∀ i j : Bool, j ≠ i → (C j).U.edges ⊆ (C i).O :=
    fun _ _ _ => Set.Subset.rfl
  let F := children C out (exposed_union k) ∅
  let G := assemble C out (hiddenChart k) (exposed_union k) ∅
  (G.obj (F.obj (privatePlan k a))).obj

/-- The entire parent point agrees, including the private entry. -/
theorem assembled_hidden (a : k) : joinedPoint k a = hiddenPoint k a :=
  children_point (fun _ : Bool => exposedChart k) (fun _ _ _ => Set.Subset.rfl)
    (hiddenChart k) (exposed_union k) (privatePlan k a)

/-- The public part is constant, but the difference between zero and
one survives internally. -/
theorem internalized_distinct :
    (joinedPoint k 1).point.1 = (joinedPoint k 0).point.1 ∧
      (joinedPoint k 1).point.2 ≠ (joinedPoint k 0).point.2 := by
  simp only [assembled_hidden]
  exact hidden_distinct k

end SHIGURE.Ariadne.ReferenceExample
