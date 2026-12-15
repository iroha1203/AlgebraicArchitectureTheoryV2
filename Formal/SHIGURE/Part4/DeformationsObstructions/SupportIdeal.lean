import Formal.SHIGURE.Part4.DeformationsObstructions.SupportChart

/-! # The ideal of squarefree products (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- The ideal on the right of (12.5), with one generator for every
choice of r+1 distinct parameters. -/
def squarefreeIdeal (k : Type u) [CommRing k] (σ : Type v) (r : ℕ) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span {p | ∃ T : Finset σ, T.card = r+1 ∧ p = ∏ i ∈ T, X i}

/-- A product indexed by a set of the required cardinality is a generator. -/
theorem prod_mem {r : ℕ} (T : Finset σ) (h : T.card = r+1) :
    (∏ i ∈ T, X i) ∈ squarefreeIdeal k σ r :=
  Ideal.subset_span ⟨T, h, rfl⟩

/-- No product of m+1 distinct variables exists in m parameters. -/
theorem squarefreeIdeal_top_degree [Fintype σ] :
    squarefreeIdeal k σ (Fintype.card σ) = ⊥ := by
  refine bot_unique (Ideal.span_le.mpr ?_)
  rintro p ⟨T, hT, rfl⟩
  exact False.elim ((Nat.not_succ_le_self _) (hT ▸ T.card_le_univ))

end SHIGURE.PartialChange
