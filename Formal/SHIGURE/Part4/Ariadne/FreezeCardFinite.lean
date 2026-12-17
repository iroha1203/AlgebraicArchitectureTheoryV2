import Formal.SHIGURE.Part4.Ariadne.FreezeCardEvaluate
import Formal.SHIGURE.Part4.Ariadne.FreezeCardValues
import Formal.SHIGURE.Part4.Ariadne.FreezeCharRead
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Counting all finite characters in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The dual of a finite cyclic group is cyclic of the same order. -/
def cyclicDual {n : ℕ} (hn : 0 < n) : (ZMod n →+ AddCircle (1 : ℚ)) ≃+ ZMod n :=
  (evaluate n).trans (valueEquiv hn).symm

/-- Evaluation at a generator gives exactly n possible characters. -/
theorem cyclic_count {n : ℕ} (hn : 0 < n) :
    Nat.card (ZMod n →+ AddCircle (1 : ℚ)) = n :=
  (Nat.card_congr (cyclicDual hn).toEquiv).trans (Nat.card_zmod n)

/-- A decomposition into cyclic groups supplies a noncanonical isomorphism
from the character module to the original group. -/
def circleDual (A : Type*) [AddCommGroup A] [Finite A] : (A →+ AddCircle (1 : ℚ)) ≃+ A := by
  classical
  apply Classical.choice
  obtain ⟨ι,_,n,h,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let p := e.trans (DirectSum.addEquivProd _)
  refine ⟨?_⟩
  exact p.addMonoidHomCongrLeft.trans
    ((Pi.addMonoidHomAddEquiv (fun i => ZMod (n i)) (AddCircle (1 : ℚ))).trans
      ((AddEquiv.piCongrRight fun i => cyclicDual (Nat.zero_lt_of_lt (h i))).trans p.symm))

/-- For finite A killed by m the same calculation holds with the prescribed
subgroup of fractions in place of the whole rational circle. -/
def finiteDual [Finite A] {m : ℕ} (a : ∀ x : A, m • x = 0) :
    Characters m A ≃+ A :=
  (charactersEquiv a).symm.trans (circleDual A)

/-- The cardinality assertion of Theorem 11.23. -/
theorem character_count [Finite A] {m : ℕ} (a : ∀ x : A, m • x = 0) :
    Nat.card (Characters m A) = Nat.card A :=
  Nat.card_congr (finiteDual a).toEquiv

end SHIGURE.Ariadne.Freeze
