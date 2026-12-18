import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge

/-! # Agreement along restrictions suffices for the union in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z


/-- Directed domains and compatibility under restriction imply
agreement on overlaps, regardless of the chosen common upper stage. -/
theorem common {K : Type u} {E : K → Type v} {I : Type w} [Preorder I]
    {S : I → Set K} (a : ∀ i, Sheet E (S i))
    (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)
    (cut : ∀ i j (h : i ≤ j) k (p : k ∈ S i), a i k p = a j k (inc h p))
    (i j : I) (k : K) (p : k ∈ S i) (q : k ∈ S j) : a i k p = a j k q := by
  obtain ⟨l,x,y⟩ := upper i j
  exact (cut i l x k p).trans (cut j l y k q).symm

end SHIGURE.Queries
