import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryLaw

/-! # From exhaustive stage tests to an ordinary model in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z


/-- Construct a model of the original theory by checking the Law
implications on sheets, with a later stage permitted for each conclusion. -/
def modelOfTests (T : Theory.{u}) {X : T.signature.SortType → Type u}
    {I : Type v} [Preorder I] [Nonempty I] {S : I → Set (Input (sig := T.signature) X)}
    (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet Answer (S i))
    (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)
    (cut : ∀ i j (h : i ≤ j) k (p : k ∈ S i), a i k p = a j k (inc h p))
    (tests : ∀ l (e : Assignment X (T.law l).context) i,
      verified (supplied (a i)) (T.law l).input e →
      ∃ j, i ≤ j ∧ verified (supplied (a j)) (T.law l).conclusion e) :
    Model T :=
  ⟨realize cov a,fun l => (law_iff cov a upper inc cut (T.law l)).mpr (tests l)⟩

end SHIGURE.Queries
