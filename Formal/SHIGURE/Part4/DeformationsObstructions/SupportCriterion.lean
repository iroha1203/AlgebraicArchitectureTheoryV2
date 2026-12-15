import Formal.SHIGURE.Part4.DeformationsObstructions.SupportProducts
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportCoefficient

/-! # The squarefree ideal of partial identities (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- All small restrictions vanish precisely when every term has
strictly more than r variables. Use the term's own support to test it. -/
theorem all_restrictions_iff (p : MvPolynomial σ k) (r : ℕ) :
    (∀ S : Finset σ, S.card ≤ r → retain k S p = 0) ↔
      ∀ d ∈ p.support, r < d.support.card := by
  constructor
  · intro h d hd
    exact lt_of_not_ge fun he =>
      (retain_zero_iff _ _).mp (h d.support he) d hd (Finset.Subset.refl _)
  · intro h S hs
    exact (retain_zero_iff _ _).mpr fun d hd he =>
      (h d hd).not_ge ((Finset.card_le_card he).trans hs)

/-- Polynomial membership version of (12.5) for arbitrary coefficients. -/
theorem mem_squarefree_iff (p : MvPolynomial σ k) (r : ℕ) :
    p ∈ squarefreeIdeal k σ r ↔ ∀ S : Finset σ, S.card ≤ r → retain k S p = 0 := by
  refine ⟨retain_of_mem_squarefree, fun h => ?_⟩
  have hm := (all_restrictions_iff p r).mp h
  rw [p.as_sum]
  exact Submodule.sum_mem _ fun d hd => large_monomial_mem d _ (hm d hd)

/-- Theorem 12.11. This inclusion tests identities of the full ideal on
all free subcharts, including the chart of zero changes. -/
theorem partial_change_iff (J : Ideal (MvPolynomial σ k)) (r : ℕ) :
    (∀ S : Finset σ, S.card ≤ r → ∀ p ∈ J, retain k S p = 0) ↔
      J ≤ squarefreeIdeal k σ r := by
  constructor
  · intro h p hp
    exact (mem_squarefree_iff p r).mpr fun S hs => h S hs p hp
  · intro h S hs p hp
    exact (mem_squarefree_iff p r).mp (h hp) S hs

/-- At the endpoint r = m the original ideal must vanish. -/
theorem all_parameters_iff [Fintype σ] (J : Ideal (MvPolynomial σ k)) :
    (∀ S : Finset σ, S.card ≤ Fintype.card σ → ∀ p ∈ J, retain k S p = 0) ↔ J = ⊥ := by
  rw [partial_change_iff, squarefreeIdeal_top_degree, le_bot_iff]

end SHIGURE.PartialChange
