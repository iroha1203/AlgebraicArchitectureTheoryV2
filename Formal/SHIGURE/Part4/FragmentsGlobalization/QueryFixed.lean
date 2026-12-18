import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryAlong

/-! # Realization on the given carriers in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}

/-- Agreement of the tuple records is equivalent to unique realization
on the fixed carriers, for arbitrary directed domains of queries. -/
theorem realization_iff {I : Type v} [Preorder I] {S : I → Set (Input (sig := sig) X)}
    (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet Answer (S i))
    (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S) :
    (∀ i j (h : i ≤ j) k (p : k ∈ S i), a i k p = a j k (inc h p)) ↔
      ∃! A : Structure sig, ∃ e : A.carrier = X,
        ∀ i k (p : k ∈ S i), (e ▸ read A : Table (sig := sig) X) k = a i k p := by
  constructor
  · intro cut
    refine ⟨realize cov a,⟨rfl,realize_at cov a (common a upper inc cut)⟩,?_⟩
    rintro B ⟨e,h⟩
    exact realize_unique cov a B e h
  · rintro ⟨A,⟨e,h⟩,_⟩ i j b k p
    exact (h i k p).symm.trans (h j k (inc b p))

end SHIGURE.Queries
