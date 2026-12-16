import Formal.SHIGURE.Part4.DoubleDescent.SumObservationNative

/-! # The change by one and minus one over the integers in Example 10.9 -/

namespace SHIGURE.SumObservation.Example
universe u

/-- The actual quantity has the same value after translation by this
nonzero correction. Neither projected observer allows that correction. -/
theorem contrast :
    (∀ p, (joint ℤ).read (pair (translate 1 (-1) p)) = (joint ℤ).read (pair p)) ∧
    Prod.fst ∘ translate (1 : ℤ) (-1) ≠ Prod.fst ∧
    Prod.snd ∘ translate (1 : ℤ) (-1) ≠ Prod.snd := by
  refine ⟨fun p => ?_, fun h => ?_, fun h => ?_⟩
  · rw [read_pair, read_pair]
    exact congrFun ((preserve_iff_central (1 : ℤ) (-1)).mpr
      ⟨add_neg_cancel _, add_comm 1⟩) p
  · have e : (0 : ℤ) + 1 = 0 := congrFun h (0,0)
    exact one_ne_zero ((zero_add _).symm.trans e)
  · have e : (0 : ℤ) + (-1) = 0 := congrFun h (0,0)
    exact (neg_ne_zero.mpr one_ne_zero) ((zero_add _).symm.trans e)

end SHIGURE.SumObservation.Example
