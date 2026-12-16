import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkLinear

/-!
# The Jacobian row space as the relations on cotangent vectors

Only local generation is used. The square of the maximal ideal and all
the equations vanish on the first-order quotient. The converse follows
by lifting linear combinations of the evaluated rows.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint
variable {k ι J : Type*} [Field k] (x : ι → k) (f : J → MvPolynomial ι k)

/-- Products of vanishing functions have zero constant and linear terms. -/
theorem square_le_rowIdeal (V : Submodule k (ι → k)) :
    pointIdeal x ^ 2 ≤ rowIdeal x V := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change aeval x a = 0 at ha
  change aeval x b = 0 at hb
  exact ⟨by rw [map_mul, ha, zero_mul], by
    rw [row_mul, ha, hb, zero_smul, zero_smul, add_zero]; exact V.zero_mem⟩

variable [Fintype ι]

/-- Every row relation lifts to a linear form in the sum of the equation
ideal and the square of the point ideal. -/
theorem linearPart_mem_sup (hf : ∀ i, aeval x (f i) = 0) (v : ι → k)
    (h : v ∈ rows x f) :
    linearPart x v ∈ Ideal.span (Set.range f) ⊔ pointIdeal x ^ 2 := by
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    have hm := remainder_mem x (f i)
    rw [hf, map_zero, sub_zero] at hm
    have he : f i ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self i)
    exact Submodule.mem_sup.mpr ⟨_, he, _, (pointIdeal x ^ 2 : Ideal _).neg_mem hm, by abel⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Ideal.add_mem _ hp hq
  | smul a p _ hp =>
    rw [map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hp

/-- The same characterization holds in the actual local ring at the point. -/
theorem linearPart_local_iff (hf : ∀ i, aeval x (f i) = 0) (v : ι → k) :
    algebraMap _ (Localization.AtPrime (pointIdeal x)) (linearPart x v) ∈
      localIdeal x (Ideal.span (Set.range f) ⊔ pointIdeal x ^ 2) ↔ v ∈ rows x f := by
  refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ (linearPart_mem_sup x f hf v h)⟩
  obtain ⟨a, ha, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (pointIdeal x).primeCompl (Localization.AtPrime (pointIdeal x)) _ _).mp h
  have hr := (rowIdeal_cancel x (rows x f) ha
    (sup_le (span_le x f hf) (square_le_rowIdeal x _) hm)).2
  rwa [row_linearPart] at hr

end SHIGURE.FirstOrder
