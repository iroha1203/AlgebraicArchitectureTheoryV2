import Formal.SHIGURE.Part6.PartialPresentations.AffineRestriction

/-! # Local uniqueness and two independent obstructions to global uniqueness

## Implementation notes

Use a single integer correction. The local model forgets it and has just
one repair. By changing its global equation between 0x = 1, 0x = 0 and
1x = 0 we can lose existence, lose uniqueness, or have both. These are
primitive affine equations of Theorem 18.18, with a zero restriction.
-/

namespace SHIGURE.Observation.Repair

open Matrix Smith

/-- The unique local repair is the zero correction. -/
abbrev LocalZero := ↥({0} : Set (Fin 1 → ℤ))

/-- Restrict by the zero matrix, with the target condition enforced. -/
def forget (M : Mat ℤ 1 1) (b : Fin 1 → ℤ) (p : ↥(solutions M b)) : LocalZero :=
  ⟨restriction M b 0 p, Matrix.zero_mulVec _⟩

/-- Every local candidate is the one permitted correction. -/
theorem local_singleton : ∃! x : Fin 1 → ℤ, x ∈ ({0} : Set (Fin 1 → ℤ)) :=
  ⟨0, rfl, fun _ h => h⟩

/-- An inconsistent global equation has no lift at the unique local repair. -/
theorem no_lift : fiber (forget 0 1) ⟨0, rfl⟩ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p _
  have e := (mem_solutions _ _ _).mp p.property
  rw [Matrix.zero_mulVec] at e
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrFun e 0)

/-- Every global integer solves the equation with both sides zero. -/
def freeRepair (n : ℤ) : ↥(solutions (0 : Mat ℤ 1 1) 0) :=
  ⟨fun _ => n, Matrix.zero_mulVec _⟩

/-- The same local requirement admits two distinct lifts in the free case. -/
theorem two_lifts :
    (fiber (forget 0 0) ⟨0, rfl⟩).Nontrivial := by
  have h (n) : freeRepair n ∈ fiber (forget 0 0) ⟨0, rfl⟩ :=
    Subtype.ext (forget 0 0 (freeRepair n)).property
  exact ⟨_, h 0, _, h 1, fun e => (zero_ne_one : (0 : ℤ) ≠ 1)
    (congrArg (fun p => p.val 0) e)⟩

/-- The identity equation removes the undetected free direction. -/
theorem one_lift : ∃! x, x ∈ fiber (forget 1 0) ⟨0, rfl⟩ := by
  refine ⟨⟨0, Matrix.mulVec_zero _⟩, Subtype.ext (forget 1 0 ⟨0, Matrix.mulVec_zero _⟩).property, fun x _ => ?_⟩
  apply Subtype.ext
  exact (Matrix.one_mulVec _).symm.trans x.property

/-- The counterexample of Proposition 18.17 in the candidate set of integers. -/
theorem lost_unique :
    (∃! x : ℤ, x ∈ ({0} : Set ℤ)) ∧ ({0} ∩ {1} : Set ℤ) = ∅ := by
  refine ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩
  ext x
  simp

end SHIGURE.Observation.Repair
