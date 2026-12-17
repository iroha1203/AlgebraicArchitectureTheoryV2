import Formal.SHIGURE.Part4.Ariadne.ParameterLawRealize
import Formal.SHIGURE.Part4.Ariadne.ParameterLawExample

/-! # Empty and translated parameter loci in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily.Loops
open Quiver CellExample
universe u
variable (k : Type u) [Field k]

/-- Setting 11.1 with both loops fixed and a genuine three-cell. -/
def parameters (g : k →ᵃ[k] k) : Set k :=
  locus (unit k) (fun _ => 0) cells (fun _ => g) (Closed.whole cells)

/-- The contextual round trip adds no further constraint when the
fixed comparison is the identity. -/
theorem parameter_iff (g : k →ᵃ[k] k) (v : k) :
    v ∈ parameters k g ↔ g v = 0 := by
  refine (mem_locus (fun _ => 1) (unit k) (fun _ => 0) v cells
    (fun _ => g) (Closed.whole cells)).trans ?_
  constructor
  · rintro ⟨_, _, hf⟩
    exact (test k g v).mp hf
  · intro hv
    refine ⟨fun _ => rfl, ?_, (test k g v).mpr hv⟩
    rw [coherent_iff]
    intro x
    change -(g v) + (g v + 0) - 0 = 0
    rw [add_zero, neg_add_cancel, sub_zero]

/-- Inconsistent fixed comparisons exclude every ambient parameter. -/
theorem empty : parameters k (AffineMap.const k k 1) = ∅ := by
  ext v
  rw [parameter_iff]
  exact iff_of_false one_ne_zero (fun h => h)

/-- The locus can consist of a single nonzero point. In particular,
evaluating the original operations only at zero would miss this family. -/
theorem translated :
    parameters k (AffineMap.id k k - AffineMap.const k k 1) = {1} := by
  ext v
  rw [parameter_iff]
  exact sub_eq_zero

end SHIGURE.Ariadne.AffineFamily.Loops
