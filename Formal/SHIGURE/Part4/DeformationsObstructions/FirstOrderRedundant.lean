import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderFiber

/-!
# Redundant Laws and local changes of generators in Theorem 12.4

The extra equation occupies the `none` row, with the original equations
indexed by `some`. For a general change of generators, taking the annihilator
of the row space compares both kernels inside the same coordinate space.
Rank-nullity then only needs finiteness of the ambient coordinates.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial
variable {k ι J L : Type*} [Field k] (x : ι → k) (f : J → MvPolynomial ι k)

/-- At a common zero in Theorem 12.4 the coefficients of a polynomial
combination enter its Jacobian row only through their values at the point. -/
theorem row_sum_mul (hf : ∀ i, aeval x (f i) = 0) (a : J → MvPolynomial ι k) (s : Finset J) :
    row x (∑ i ∈ s, a i * f i) = ∑ i ∈ s, aeval x (a i) • row x (f i) := by
  calc
    _ = ∑ i ∈ s, row x (a i * f i) := by
      funext j
      simp only [row, map_sum, Finset.sum_apply]
    _ = _ := Finset.sum_congr rfl fun i _ => row_multiple x (hf i) (a i)

/-- Adding the redundant Law of Theorem 12.4 preserves the entire row space,
including when the combination has empty support. -/
theorem rows_redundant (hf : ∀ i, aeval x (f i) = 0) (a : J → MvPolynomial ι k) (s : Finset J) :
    rows x (Option.elim · (∑ i ∈ s, a i * f i) f) = rows x f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      change row x (∑ i ∈ s, a i * f i) ∈ rows x f
      rw [row_sum_mul x f hf]
      exact Submodule.sum_mem _ fun i _ =>
        (rows x f).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    | some i => exact Submodule.subset_span ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨some i, rfl⟩

variable [Fintype ι]

/-- The kernel test in Theorem 12.4 factors through the row space because
the rows killing a fixed direction form a subspace. -/
theorem mem_directions_iff (v : ι → k) :
    v ∈ Directions x f ↔ rows x f ≤ annihilator v := by
  change (jacobian x f).mulVec v = 0 ↔ _
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  · intro h
    funext i
    exact h (show row x (f i) ∈ rows x f from Submodule.subset_span ⟨i, rfl⟩)

/-- The dimension formula in Theorem 12.4 counts independent equations at
first order, allowing arbitrary redundancies in the family. -/
theorem rank_add_finrank_directions :
    (jacobian x f).rank + Module.finrank k (Directions x f) = Fintype.card ι :=
  (jacobian x f).mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_pi k)

variable (g : L → MvPolynomial ι k)

/-- At a common zero, changing generators locally as in Theorem 12.4
preserves the subspace of first-order directions in the ambient space. -/
theorem directions_eq (hf : ∀ i, aeval x (f i) = 0)
    (h : localIdeal x (Ideal.span (Set.range g)) = localIdeal x (Ideal.span (Set.range f))) :
    Directions x g = Directions x f := by
  apply Submodule.ext
  intro v
  rw [mem_directions_iff, mem_directions_iff, rows_eq x f g hf h]

/-- The Jacobian rank in Theorem 12.4 is independent of the local generating
family at the specified point, even when the number of rows changes. -/
theorem rank_eq (hf : ∀ i, aeval x (f i) = 0)
    (h : localIdeal x (Ideal.span (Set.range g)) = localIdeal x (Ideal.span (Set.range f))) :
    (jacobian x g).rank = (jacobian x f).rank := by
  have e := rank_add_finrank_directions x g
  rw [directions_eq x f g hf h, ← rank_add_finrank_directions x f] at e
  exact Nat.add_right_cancel e

end SHIGURE.FirstOrder
