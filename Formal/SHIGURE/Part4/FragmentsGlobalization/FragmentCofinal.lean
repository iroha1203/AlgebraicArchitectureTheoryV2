import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStages
import Mathlib.Data.Set.Countable

/-! # A sequence of stages cofinal in the original diagram of Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
variable {c : DeclarationCover U} [Preorder c.Index]

/-- Enumerate a countable cofinal set and successively choose common
upper bounds. No assumption of a greatest element or linear order is used. -/
theorem sequence (h : Filtered c) {S : Set c.Index} (hc : S.Countable)
    (hs : ∀ i, ∃ j ∈ S, i ≤ j) :
    ∃ a : ℕ → c.Index, Monotone a ∧ ∀ i, ∃ n, i ≤ a n := by
  obtain ⟨i⟩ := h.inhabited
  obtain ⟨j,hj,_⟩ := hs i
  obtain ⟨e,rfl⟩ := hc.exists_eq_range ⟨j,hj⟩
  choose upper l r using h.later
  let a : ℕ → c.Index := Nat.rec (e 0) (fun n prev => upper prev (e (n+1)))
  refine ⟨a,monotone_nat_of_le_succ (fun n => l (a n) (e (n+1))),?_⟩
  intro k
  obtain ⟨_,⟨n,rfl⟩,b⟩ := hs k
  refine ⟨n, le_trans b ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ n => exact r (a n) (e (n+1))

end SHIGURE.Fragments
