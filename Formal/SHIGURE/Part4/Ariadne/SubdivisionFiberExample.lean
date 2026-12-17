import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberBlocks
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalExample
import Formal.SHIGURE.Part4.Ariadne.ScalarExample

/-! # The additional internal direction of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CellExample ReferenceExample Factor
universe o u v w

/-- An admissible direction excluded by another local support
produces a nonzero element over the old zero vector. -/
theorem direction {k : Type o} [Field k] {G : Type u} {Y : Type v} {A : Type w}
    [Zero G] [Zero Y] [AddCommGroup A] [Module k A]
    (P Q : Submodule k A) (T : G ≃ Y × P) (ht : T 0 = 0) (h : ∃ a, a ∈ P ∧ a ∉ Q) :
    ∃ x, x ≠ 0 ∧ (T x).1 = 0 ∧ (T x).2.val ∉ Q := by
  obtain ⟨a,ha,hn⟩ := h
  let b : P := ⟨a, ha⟩
  obtain ⟨x,hx⟩ := T.surjective (0,b)
  refine ⟨x, ?_, congrArg Prod.fst hx, ?_⟩
  · intro h
    rw [h,ht] at hx
    have eq : (0 : P) = b := congrArg Prod.snd hx
    apply hn
    change b.val ∈ Q
    rw [← eq]
    exact Q.zero_mem
  · rw [hx]
    exact hn

/-- On the two loops there is a kernel vector projecting to zero
whose extra coordinate cannot occur on the first loop alone. -/
theorem internal_loop (k : Type o) [Field k] :
    let H := ReferenceExample.frame (1 : Multiplicative k)
    let F := unitFactor H (loop true)
    let T := F.privateKernel k sample ((eligible true).mpr rfl) ∅ (Closed.whole cells)
      (fun _ h => h) (scalar_linear k) H (fun _ h => h.elim)
    ∃ x, x ≠ 0 ∧ (T x).1 = 0 ∧ (T x).2.val ∉ F.supplement k ReferenceExample.firstLoop := by
  intro H F T
  exact direction (F.supplement k (Closed.whole cells)) (F.supplement k ReferenceExample.firstLoop)
    T.toEquiv (map_zero T) (local_parameter (Multiplicative k))

end SHIGURE.Ariadne.Subdivision
