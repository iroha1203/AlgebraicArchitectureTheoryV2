import Formal.SHIGURE.Part4.Ariadne.FiberExample

/-! # Inconsistency despite a zero-dimensional public space -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Fiber
universe u
variable (k : Type u) [Field k]

/-- A local solution with the fixed one-skeleton exists exactly for zero demand. -/
theorem frozen_iff (a : k) : (relation (frozenSystem k a)).Nonempty ↔ a = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := (mem_iff _ _).mp hz
    have h : (frozenSystem k a).equation (x, z) = (frozenSystem k a).r :=
      eq_sub_iff_add_eq.mp hx
    have he := actual_equation k (scalar_linear k) frozen ∅ (Closed.whole cells)
      (frame (Multiplicative.ofAdd a)) (fun _ h => False.elim h) x z
    rw [frozen_zero k ((Partition.split k frozen ∅ (Closed.whole cells) _).symm (x, z)), map_zero] at he
    exact (frozen_target k a).mp (h.symm.trans he)
  · intro h
    refine ⟨0, (mem_iff _ _).mpr ?_⟩
    rw [(frozen_target k a).mpr h, map_zero, sub_zero]
    exact Submodule.zero_mem _

/-- Keeping the same loops fixed gives both possibilities, over every field. -/
theorem frozen_empty :
    relation (frozenSystem k 1) = ∅ ∧ (relation (frozenSystem k 0)).Nonempty :=
  ⟨Set.not_nonempty_iff_eq_empty.mp (mt (frozen_iff k 1).mp one_ne_zero),
    (frozen_iff k 0).mpr rfl⟩

end SHIGURE.Ariadne.ReferenceExample
