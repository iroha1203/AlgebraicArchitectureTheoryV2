import Formal.SHIGURE.Part4.DeformationsObstructions.SupportIdeal
import Mathlib.RingTheory.Ideal.Maps

/-! # Squarefree divisors and partial changes (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- For the support criterion in Theorem 12.11, choose r+1 distinct
indices from the support. Their squarefree product divides the monomial
over any commutative coefficient ring, giving membership in (12.5). -/
theorem large_monomial_mem {r : ℕ} (d : σ →₀ ℕ) (a : k) (h : r < d.support.card) :
    monomial d a ∈ squarefreeIdeal k σ r := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  refine Ideal.mem_of_dvd _ ?_ (prod_mem (k := k) (r := r) T hcard)
  rw [monomial_eq, Finsupp.prod]
  refine dvd_mul_of_dvd_right ?_ _
  refine dvd_trans (Finset.prod_dvd_prod_of_subset T d.support X hT) ?_
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => dvd_pow_self _ (Finsupp.mem_support_iff.mp hi)

/-- The forward implication from (12.5) to vanishing in Theorem 12.11.
Every generator loses at least one factor when at most r variables
are retained, so the whole ideal lies in the kernel of `retain`. -/
theorem retain_of_mem_squarefree {r : ℕ} {p : MvPolynomial σ k}
    (h : p ∈ squarefreeIdeal k σ r) (S : Finset σ) (hS : S.card ≤ r) :
    retain k S p = 0 := by
  have hle : squarefreeIdeal k σ r ≤ RingHom.ker (retain k S) := by
    apply Ideal.span_le.mpr
    rintro q ⟨T, hT, rfl⟩
    have hlt : S.card < T.card := by rw [hT]; exact Nat.lt_succ_of_le hS
    obtain ⟨i, hi, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    apply RingHom.mem_ker.mpr
    rw [map_prod]
    exact Finset.prod_eq_zero hi (retain_of_notMem S hout)
  exact RingHom.mem_ker.mp (hle h)

end SHIGURE.PartialChange
