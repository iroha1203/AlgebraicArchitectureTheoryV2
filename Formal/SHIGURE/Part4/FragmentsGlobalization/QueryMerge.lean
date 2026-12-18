import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryInput

/-! # Amalgamating records for dependent queries in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z


/-- A record on a subset of the input keys. Its domain is independent
of whether an operation is defined at a recorded tuple. -/
abbrev Sheet {K : Type u} (E : K → Type v) (S : Set K) :=
  ∀ k, k ∈ S → E k

variable {K : Type u} {E : K → Type v} {I : Type w}
  {S : I → Set K} (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet E (S i))

/-- Pick an available answer, without requiring a default inhabitant. -/
def merge (k : K) : E k :=
  a (cov k).choose k (cov k).choose_spec

/-- Overlap agreement implies that every recorded entry is respected. -/
theorem merge_at (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), a i k p = a j k q)
    (i : I) (k : K) (p : k ∈ S i) :
    merge cov a k = a i k p := agree _ _ k (cov k).choose_spec p

include cov in
/-- No other answer function can agree with all entries. -/
theorem determined {b d : ∀ k, E k}
    (hb : ∀ i k (p : k ∈ S i), b k = a i k p)
    (hd : ∀ i k (p : k ∈ S i), d k = a i k p) : b = d := by
  funext k
  obtain ⟨i,p⟩ := cov k
  exact (hb i k p).trans (hd i k p).symm

end SHIGURE.Queries
