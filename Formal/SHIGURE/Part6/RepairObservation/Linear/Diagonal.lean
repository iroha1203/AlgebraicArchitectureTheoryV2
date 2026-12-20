import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Mathlib.LinearAlgebra.Prod

/-! # The first scope in Example 21.7

For the two fixed loop readings the empty permission set gives the
diagonal image. We keep the unused second correction coordinate. This
also exhibits a nontrivial difference that is invisible to the obstruction.

## Implementation notes

The calculation works over every field. The specialization to the network
of Example 11.14 uses the three-element field. The two projections below
are the coordinates of the given equation, not independent unknown maps.
-/

namespace SHIGURE.Correction.Diagonal

open Module
variable (k : Type*) [Field k]

/-- With both candidate edges frozen the two faces read the same u. -/
def problem : Correction k (k × k) (k × k) (k × k) where
  D := (LinearMap.fst k k k).prod (LinearMap.fst k k k)
  B := LinearMap.id
  b := 0

/-- The face readings ignore the second allowed coordinate. -/
theorem correction (u h : k) : (problem k).D (u, h) = (u, u) := rfl

/-- The right hand side consists of the two unknown inputs. -/
theorem rhs (v : k × k) : (problem k).rhs v = v := zero_add _

/-- Difference of the two face readings, in the order used in Example 21.7. -/
def difference : Dual k (k × k) := LinearMap.snd k k k - LinearMap.fst k k k

/-- The difference kills precisely the common readings. -/
theorem difference_apply (x y : k) : difference k (x, y) = y - x := rfl

/-- The proposed functional is a left null vector. -/
theorem left_null : (difference k).comp (problem k).D = 0 :=
  LinearMap.ext fun p => sub_self p.1

/-- The difference test detects every obstruction in this scope. -/
theorem solvable (x y : k) : (problem k).Solvable (x, y) ↔ y = x := by
  constructor
  · intro h
    have e := (problem k).annihilates (left_null k) h
    rwa [rhs, difference_apply, sub_eq_zero] at e
  · rintro rfl
    exact ⟨(y, 0), (rhs k (y, y)).symm⟩

/-- Example 21.7. A solution and an impossibility certificate in the same system. -/
theorem contrast :
    (problem k).Solvable (1, 1) ∧ ¬ (problem k).Solvable (0, 1) ∧
      (difference k) ((problem k).rhs (0, 1)) = 1 := by
  rw [solvable, solvable, rhs, difference_apply, sub_zero]
  exact ⟨rfl, one_ne_zero, rfl⟩

/-- The zero obstruction does not mean that all right hand sides agree. -/
theorem distinct_kernels :
    (problem k).direction (1, 1) = 0 ∧ (problem k).B (1, 1) ≠ 0 :=
  ⟨((problem k).direction_eq_zero _).mpr ⟨(1, 0), rfl⟩,
    fun e => one_ne_zero (congrArg Prod.fst e)⟩

end SHIGURE.Correction.Diagonal
