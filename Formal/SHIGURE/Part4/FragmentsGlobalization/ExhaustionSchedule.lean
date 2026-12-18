import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRows
import Mathlib.Data.Set.Finite.Basic

/-! # Exhausting all equations with finite support in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]

/-- A finite set is seen in a common stage of the variable cover. -/
theorem eventually_ready {U : ℕ → Set I} (m : Monotone U)
    (cov : ∀ i, ∃ n, i ∈ U n) {s : Set I} (hs : s.Finite) : ∃ n, s ⊆ U n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert i s _ _ ih =>
    obtain ⟨n,hn⟩ := cov i
    obtain ⟨k,hk⟩ := ih
    exact ⟨max n k,Set.insert_subset (m (le_max_left _ _) hn)
      (Set.Subset.trans hk (m (le_max_right _ _)))⟩

/-- One may include every equation as soon as its variables are present.
Finiteness is used here to show that none is permanently omitted. -/
def earliest (L : Rows A B) {U : ℕ → Set I} (m : Monotone U)
    (cov : ∀ i, ∃ n, i ∈ U n) : Schedule L where
  vars := U
  eqs n := {j | L.reads j ⊆ U n}
  inc := m
  more := fun _ _ h _ p => Set.Subset.trans p (m h)
  seen := cov
  tested j := eventually_ready m cov (L.finite j)
  ready _ _ h := h

end Equations

end SHIGURE.Exhaustion
