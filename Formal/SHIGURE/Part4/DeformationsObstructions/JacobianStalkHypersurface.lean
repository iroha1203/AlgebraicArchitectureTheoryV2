import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkCriterion

/-! # The one-equation case of the Jacobian criterion -/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint IsLocalRing RingTheory Sequence
variable {k ι : Type*} [Field k] (x : ι → k) (p : MvPolynomial ι k)

/-- A nonzero equation vanishing at the point cuts a regular hypersurface
in the sense of regular sequences, even when the quotient is singular. -/
theorem singleton_regular (hp : p ∈ pointIdeal x) (hn : p ≠ 0) :
    IsRegular (Ambient x) [algebraMap _ (Ambient x) p] := by
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Ambient x) (pointIdeal x) p).mpr hp
  have hne : algebraMap _ (Ambient x) p ≠ 0 := by
    intro he
    apply hn
    apply IsLocalization.injective (Ambient x) (pointIdeal x).primeCompl_le_nonZeroDivisors
    rw [map_zero]
    exact he
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (fun r hr => (List.mem_singleton.mp hr).symm ▸ hm)).mpr
  rw [isWeaklyRegular_cons_iff]
  exact ⟨mul_right_injective₀ hne, IsWeaklyRegular.nil _ _⟩

/-- The principal equation in the localized ideal. -/
theorem singleton_ideal :
    Ideal.ofList [algebraMap _ (Ambient x) p] = localIdeal x (Ideal.span {p}) := by
  rw [Ideal.ofList_singleton, localIdeal, Ideal.map_span, Set.image_singleton]

variable [Fintype ι]

/-- The local dimension of a hypersurface drops by one. -/
theorem hypersurface_dimension (hp : p ∈ pointIdeal x) (hn : p ≠ 0) :
    ringKrullDim (Chart x (Ideal.span {p})) = ↑(Nat.card ι - 1) := by
  have h := (regular_dimension x _ (singleton_regular x p hp hn)).2
  rw [singleton_ideal x p] at h
  exact h

/-- At a rational point, a nonzero hypersurface equation has to contribute one row. -/
theorem hypersurface_smooth (hp : p ∈ pointIdeal x) (hn : p ≠ 0) :
    Algebra.FormallySmooth k (Chart x (Ideal.span {p})) ↔
      (jacobian x (fun _ : Unit => p)).rank = 1 :=
  smooth_iff x _ _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp))
    (by rw [Set.range_const]) _ (singleton_regular x p hp hn) (singleton_ideal x p)

end SHIGURE.FirstOrder
