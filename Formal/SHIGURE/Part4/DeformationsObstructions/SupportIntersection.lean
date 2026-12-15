import Formal.SHIGURE.Part4.DeformationsObstructions.SupportKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportDegree

/-! # The common kernel and the size of the support (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- The intersection of all partial-chart kernels in (12.5). -/
theorem iInf_omitted (k : Type u) [CommRing k] (σ : Type v) (r : ℕ) :
    (⨅ S : Finset σ, ⨅ (_ : S.card ≤ r), omitted k S) = squarefreeIdeal k σ r := by
  apply le_antisymm
  · apply (partial_change_iff _ r).mp
    intro S hS p hp
    apply RingHom.mem_ker.mp
    rw [ker_retain]
    exact (iInf₂_le S hS : (⨅ T : Finset σ, ⨅ (_ : T.card ≤ r), omitted k T) ≤
      omitted k S) hp
  · refine le_iInf₂ fun S hS => ?_
    rw [← ker_retain]
    exact fun _ hp => RingHom.mem_ker.mpr (retain_of_mem_squarefree hp S hS)

/-- The support minimum gives the exact
threshold for individual residuals over an arbitrary commutative ring. -/
theorem threshold_iff (p : MvPolynomial σ k) (r : ℕ) :
    p ∈ squarefreeIdeal k σ r ↔ ((r+1 : ℕ) : ℕ∞) ≤ minSupportSize p := by
  rw [mem_squarefree_iff, all_restrictions_iff, le_minSupportSize_iff]
  rfl

end SHIGURE.PartialChange
