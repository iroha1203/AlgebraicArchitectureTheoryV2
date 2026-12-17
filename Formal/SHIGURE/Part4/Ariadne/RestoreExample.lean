import Formal.SHIGURE.Part4.Ariadne.RestoreExtract
import Formal.SHIGURE.Part4.Ariadne.DemandExample

/-! # Distinct candidate tuples for the same full permission set in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open Demand Restore
universe u
variable (k : Type u) [Field k] [Fintype layout.Candidate] (g : Multiplicative k)

/-- The actual repair supported on the right loop supplies an
accepted tuple, whereas the zero tuple fails for the very same
permission set when the face comparison is nonidentity. -/
theorem prescribed_pair (hg : g ≠ 1) :
    let F := B k layout (selection (Multiplicative k)) (scalar_linear k)
    let o := demand k layout (selection (Multiplicative k)) (scalar_linear k) (fixed_loop g)
    (∑ d, F d ((repair g).coord d.val)) = o ∧ (∑ d, F d 0) ≠ o := by
  intro F o
  refine ⟨necessary k layout (selection (Multiplicative k)) (scalar_linear k)
    (fixed_loop g) (fun d => (repair g).coord d.val) Set.univ ⟨repair g, fun _ => rfl⟩, ?_⟩
  simp only [map_zero, Finset.sum_const_zero]
  exact (demand_ne_zero k g hg).symm

end SHIGURE.Ariadne.ReferenceExample
