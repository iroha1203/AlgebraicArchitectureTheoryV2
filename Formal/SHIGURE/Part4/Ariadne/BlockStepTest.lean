import Formal.SHIGURE.Part4.Ariadne.BlockStepComparison
import Formal.SHIGURE.Part4.Ariadne.BlockStepRefinement
import Formal.SHIGURE.Part4.Ariadne.RecodeExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Grouping both copies and refining back to the repeated cover -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly BlockStep Recode Reassemble
universe u
variable (k : Type u) [Field k]

/-- The one-member cover is the union of both copies. -/
theorem copies_union :
    Closed.union (fun _ : Bool => (repeatedChart k).U) = (singleChart k ()).U := by
  apply Closed.ext <;> simp only [Closed.union, Set.iUnion_const] <;> rfl

/-- Merging the two copies by their shared values computes the one-chart
comparison, even on vertex automorphisms. -/
theorem merge_copies (S : Set freeLayout.Candidate) :
    changeTo (twoCopies k S) (oneCopy k S) ⋙ member (singleChart k) S () =
      BlockStep.select (fun _ : Bool => repeatedChart k) S id ⋙
        assemble (fun _ : Bool => repeatedChart k) (repeated_external k)
          (singleChart k ()) (copies_union k) S :=
  change_assemble (fun _ : Bool => repeatedChart k) (repeated_external k)
    (repeated_cover k).1.2 (singleChart k)
    (fun i j h => (h (Subsingleton.elim j i)).elim)
    ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
     fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩
    id () (repeated_external k) (copies_union k) S

/-- Each component of the inverse operation is the actual refinement. -/
theorem refine_copies (S : Set freeLayout.Candidate) (i : Bool) :
    changeTo (oneCopy k S) (twoCopies k S) ⋙ member (fun _ : Bool => repeatedChart k) S i =
      member (singleChart k) S () ⋙
        subchart (singleChart k ()) (repeatedChart k) (Closed.Sub.refl _) S :=
  refinement (singleChart k) (fun i j h => (h (Subsingleton.elim j i)).elim)
    ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
     fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩
    (fun _ : Bool => repeatedChart k) (repeated_external k)
    (repeated_cover k).1.2 (fun _ => ()) (fun _ => Closed.Sub.refl _) S i

end SHIGURE.Ariadne.ReferenceExample
