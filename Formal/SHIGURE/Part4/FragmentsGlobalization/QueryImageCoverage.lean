import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMapIff

/-! # Directed coverage for queried states in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}

/-- Ordinary pointwise coverage under directed restrictions is enough
to gather any finite number of states on a single sheet. -/
theorem finite_states {I : Type v} [Preorder I] [Nonempty I] {S : I → Set (State A)}
    (cov : ∀ k, ∃ i, k ∈ S i) (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)
    (D : Set (State A)) (hd : D.Finite) : ∃ i, D ⊆ S i := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,_,k⟩ := later cov upper inc D hd i
  exact ⟨j,k⟩

end SHIGURE.Queries
