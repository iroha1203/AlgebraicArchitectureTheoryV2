import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreMembers
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivExample
import Formal.SHIGURE.Part4.Ariadne.ScalarExample
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # The free coordinate in an actual generated family of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory CellExample ReferenceExample Factor Assembly
universe o

/-- The first loop is fixed and only the second loop is subdivided.
Two distinct generated objects on the singleton cover have the same
contraction. The first parameter cannot just be discarded. -/
theorem generated_loop (k : Type o) [Field k] :
    let H := ReferenceExample.frame (1 : Multiplicative k)
    let F := unitFactor H (loop true)
    let h := (eligible true).mpr rfl
    letI := scalar_finite k
    letI := F.finite k
    let U := fun _ : Unit => Closed.whole cells
    let V := fun j => part (loop true) (U j)
    let C := members k (F.linear k (scalar_linear k)) (layout (loop true) sample)
      (F.frame H) ((F.fixed_iff H sample.P).mpr (fixed_loop _)) (shape_finite (loop true) cells_isFinite) V
    let oC : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O :=
      fun i j h => (h (Subsingleton.elim j i)).elim
    let f := Unify.coordinates C oC (scope (loop true) sample h ∅)
    ∃ A B, f.obj A ≠ f.obj B ∧ (F.shrink sample h ∅ H).obj A = (F.shrink sample h ∅ H).obj B := by
  intro H F h U V C oC f
  have hc : Closed.Covers U :=
    ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
      fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩
  obtain ⟨A,ha,_⟩ := loop_change (Multiplicative k)
  exact ⟨_, A, (Unify.bijective C oC (covers (loop true) U hc) _).injective.ne ha,
    CategoryTheory.Functor.congr_obj (F.insertZero_shrink sample h ∅ H) _⟩

end SHIGURE.Ariadne.Subdivision
