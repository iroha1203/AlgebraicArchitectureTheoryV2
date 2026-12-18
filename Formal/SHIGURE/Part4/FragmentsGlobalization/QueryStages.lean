import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryWitness
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryAlong

/-! # Common later stages for finite verifications in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}
  {Γ : List sig.SortType}
section

variable {K : Type u} {I : Type v} [Preorder I] {S : I → Set K}
  (cov : ∀ k, ∃ i, k ∈ S i) (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)

include cov upper inc in
/-- The stage may be chosen above any prescribed earlier stage. -/
theorem later (B : Set K) (hb : B.Finite) (i : I) :
    ∃ j, i ≤ j ∧ B ⊆ S j := by
  induction B, hb using Set.Finite.induction_on with
  | empty => exact ⟨i,le_rfl,Set.empty_subset _⟩
  | @insert k B _ _ ih =>
    obtain ⟨j,hj,hb⟩ := ih
    obtain ⟨l,hl⟩ := cov k
    obtain ⟨m,f,g⟩ := upper j l
    exact ⟨m,hj.trans f,Set.insert_subset (inc g hl) (hb.trans (inc f))⟩

end

variable {I : Type v} [Preorder I] {S : I → Set (Input (sig := sig) X)}
  (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet Answer (S i))
  (upper : ∀ i j : I, ∃ l, i ≤ l ∧ j ≤ l) (inc : Monotone S)
  (cut : ∀ i j (h : i ≤ j) k (p : k ∈ S i), a i k p = a j k (inc h p))

include cov upper inc cut in
/-- A witness in the merged table is already verified on a single
sheet above any given index, including all its primitive facts. -/
theorem at_stage (p : Formula sig Γ) (e : Assignment X Γ)
    (h : verified (all (merge cov a)) p e) (i : I) :
    ∃ j, i ≤ j ∧ verified (supplied (a j)) p e := by
  obtain ⟨B,hb,f⟩ := finite_witness _ _ _ h
  obtain ⟨j,hj,k⟩ := later cov upper inc B hb i
  refine ⟨j,hj,f _ ?_⟩
  intro x hx y b
  exact ⟨k hx,(merge_at cov a (common a upper inc cut) j x (k hx)).symm.trans b⟩

include cov upper inc cut in
/-- A verification on any sheet survives gluing. -/
theorem from_stage (p : Formula sig Γ) (e : Assignment X Γ)
    (i : I) (h : verified (supplied (a i)) p e) :
    verified (all (merge cov a)) p e := by
  obtain ⟨_,_,f⟩ := finite_witness _ _ _ h
  apply f
  rintro k _ y ⟨b,e⟩
  exact (merge_at cov a (common a upper inc cut) i k b).trans e

end SHIGURE.Queries
