import Formal.SHIGURE.Part6.RepairObservation.Charts.Solve

/-! # Free coordinates and the kernel on a determinantal chart

## Implementation notes

We extend the free coordinates by zero and subtract the regular pivot
solution of their image. The difference lies in the kernel and retains
the specified free entries. Uniqueness follows by restricting to the
invertible block. This supplies coordinates without choosing a complement.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Pivot

open Matrix

variable {R : Type*} [CommRing R] {I : Type*} {N : Type*} {r : ℕ}
  (p : Pivot I N r) (A : Matrix I N R)

/-- Original column indices outside the selected block. -/
abbrev Free := {j : N // ∀ a, j ≠ p.col a}

/-- The pivot columns are distinct over any nonzero coefficient ring. -/
theorem col_injective [Nontrivial R] (h : p.Valid A) : Function.Injective p.col := by
  intro a b e
  by_contra hn
  apply h.unit.ne_zero
  exact det_zero_of_column_eq hn (fun i => congrArg (A (p.row i)) e)

variable [DecidableEq N]

/-- Extend a tuple on the free coordinates by zero at every pivot index. -/
def extendFree (v : p.Free → R) : N → R :=
  fun j => if hj : ∀ a, j ≠ p.col a then v ⟨j, hj⟩ else 0

/-- A vector vanishing on free coordinates is recovered by retaining
only the entries at the selected columns and inserting them back. -/
theorem insert_support (h : p.Valid A) (x : N → R) (hx : ∀ j : p.Free, x j = 0) :
    p.insertCols R *ᵥ (x ∘ p.col) = x := by
  rcases subsingleton_or_nontrivial R with hs | hn
  · exact Subsingleton.elim _ _
  have hi := p.col_injective A h
  funext j
  by_cases hj : ∀ a, j ≠ p.col a
  · exact (p.insertCols_free _ j hj).trans (hx ⟨j, hj⟩).symm
  · obtain ⟨a, ha⟩ := not_forall.mp hj
    have ea := not_ne_iff.mp ha
    subst j
    exact p.insertCols_pivot hi (x ∘ p.col) a

variable [Fintype N]

/-- Kernel elements with every free coordinate zero vanish everywhere. -/
theorem kernel_zero (h : p.Valid A) (x : N → R) (ha : A *ᵥ x = 0)
    (hx : ∀ j : p.Free, x j = 0) : x = 0 := by
  have he := p.insert_support A h x hx
  have hp : p.block A *ᵥ (x ∘ p.col) = 0 := by
    have e : A *ᵥ (p.insertCols R *ᵥ (x ∘ p.col)) = 0 := by rw [he, ha]
    rw [mulVec_mulVec, p.mul_insertCols] at e
    exact funext fun i => congrFun e (p.row i)
  have hz : x ∘ p.col = 0 := by
    have e := congrArg (fun y => (p.block A)⁻¹ *ᵥ y) hp
    simpa only [mulVec_mulVec, (p.block A).nonsing_inv_mul h.unit, one_mulVec, mulVec_zero] using e
  rw [hz, mulVec_zero] at he
  exact he.symm

/-- The kernel element with prescribed free coordinates in Proposition 21.13. -/
def liftFree (v : p.Free → R) : N → R :=
  p.extendFree v - p.solve A (A *ᵥ p.extendFree v)

/-- The lift is killed by the original matrix over the entire ring. -/
theorem liftFree_kernel (h : p.Valid A) (v : p.Free → R) :
    A *ᵥ p.liftFree A v = 0 := by
  rw [liftFree, mulVec_sub, p.solve_image A h, sub_self]

/-- The lift keeps all free entries literally unchanged. -/
theorem liftFree_apply (v : p.Free → R) (j : p.Free) : p.liftFree A v j = v j := by
  rw [liftFree, Pi.sub_apply, p.solve_free A _ _ j.property, sub_zero]
  exact dif_pos j.property

end SHIGURE.RepairCharts.Pivot
