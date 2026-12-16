import Formal.SHIGURE.Part4.Ariadne.UnifyProject
import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest

/-! # A nontrivial symmetry survives projection with no permissions -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Assembly Fiber Unify
universe u
variable (k : Type u) [Field k]

/-- Every member sees all the edges of the other member. -/
theorem repeated_external : ∀ i j : Bool, j ≠ i →
    (repeatedChart k).U.edges ⊆ (repeatedChart k).O := fun _ _ _ => Set.Subset.rfl

/-- The projection of two different comparisons cannot coincide, even though
they fix both edges and the permission set is empty. -/
theorem repeated_detect (g : Multiplicative k) (h : g ≠ 1) :
    let F := coordinates (fun _ : Bool => repeatedChart k) (repeated_external k) ∅
    F.map (loopAction g) ≠ F.map (𝟙 (staticRepair (Multiplicative k))) := by
  intro F he
  have eq := map_injective (fun _ : Bool => repeatedChart k) (repeated_external k)
    (repeated_cover k).1.2 he
  exact h (congrArg (fun f : staticRepair (Multiplicative k) ⟶ staticRepair (Multiplicative k) =>
    arrow (f.app vertex)) eq)

end SHIGURE.Ariadne.ReferenceExample
