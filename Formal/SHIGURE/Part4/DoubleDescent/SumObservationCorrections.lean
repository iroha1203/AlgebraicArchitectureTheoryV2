import Formal.SHIGURE.Part4.DoubleDescent.SumObservationNative

/-! # Corrections preserving the fixed sum of Example 10.9 -/

namespace SHIGURE.SumObservation
universe u
variable {A : Type u} [AddCommGroup A]

/-- The preservation equation of Example 10.9 is exactly the zero-sum condition. -/
theorem preserve_iff (a b : A) :
    observe ∘ translate a b = observe ↔ a + b = 0 :=
  (preserve_iff_central a b).trans (and_iff_left (add_comm a))

/-- On the declared quantity the full family of allowed corrections consists of
the pairs with second entry the additive inverse of the first. -/
theorem quantity_iff (a b : A) :
    (∀ p, (joint A).read (pair (translate a b p)) = (joint A).read (pair p)) ↔
      b = -a := by
  change (∀ p, (observe ∘ translate a b) p = observe p) ↔ _
  rw [← funext_iff, preserve_iff]
  exact add_eq_zero_iff_eq_neg'

/-- The independent local tests lose every correction with nonzero first entry. -/
theorem lost (a : A) (h : a ≠ 0) :
    observe ∘ translate a (-a) = observe ∧
      ¬ (Prod.fst ∘ translate a (-a) = Prod.fst ∧
        Prod.snd ∘ translate a (-a) = Prod.snd) :=
  ⟨(preserve_iff _ _).mpr (add_neg_cancel _),
    fun e => h ((projections_iff _ _).mp e).1⟩

end SHIGURE.SumObservation
