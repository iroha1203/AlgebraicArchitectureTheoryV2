import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.QuerySemantics
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryGlobal

/-! # Exact test of each Law in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}
  {Γ : List sig.SortType}
variable {I : Type v} [Preorder I] [Nonempty I] {S : I → Set (Input (sig := sig) X)}
  (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet Answer (S i))
  (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)
  (cut : ∀ i j (h : i ≤ j) k (p : k ∈ S i), a i k p = a j k (inc h p))

omit [Nonempty I] [Preorder I] in
/-- Satisfaction by the actual merged structure reads the merged table. -/
theorem merged_iff (p : Formula sig Γ) (e : Assignment X Γ) :
    verified (all (merge cov a)) p e ↔ p.Holds (realize cov a) e := by
  have k := verified_iff (decode (merge cov a)) p e
  rw [read_decode] at k
  exact k

include upper inc cut in
/-- A true antecedent seen on one sheet must be accompanied by evidence
for the conclusion on some common later sheet. This is necessary and
sufficient, with all assignments checked. -/
theorem law_iff (l : Law sig) :
    l.Holds (realize cov a) ↔
      ∀ (e : Assignment X l.context) i, verified (supplied (a i)) l.input e →
        ∃ j, i ≤ j ∧ verified (supplied (a j)) l.conclusion e := by
  rw [Law.holds_iff]
  constructor
  · intro h e i hi
    have fact := (merged_iff cov a _ _).mp (from_stage cov a upper inc cut _ _ i hi)
    exact at_stage cov a upper inc cut _ _ ((merged_iff cov a _ _).mpr (h e fact)) i
  · intro h e he
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j,_,hj⟩ := at_stage cov a upper inc cut _ _ ((merged_iff cov a _ _).mpr he) i
    obtain ⟨k,_,hk⟩ := h e j hj
    exact (merged_iff cov a _ _).mp (from_stage cov a upper inc cut _ _ k hk)

end SHIGURE.Queries
