import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # A quotient of the same finite dimension (Lemma C.2) -/

namespace SHIGURE.RationalPoint
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

/-- Any new nonzero equation in a domain would decrease its finite dimension.
In particular the test applies to a proposed set of local defining equations. -/
theorem injective_of_dimension (f : R →+* S) (hf : Function.Surjective f)
    {n : ℕ} (hd : ringKrullDim R ≤ n) (hs : (n : WithBot ℕ∞) ≤ ringKrullDim S) :
    Function.Injective f := by
  intro x y hxy
  by_contra h
  have hz := ringKrullDim_succ_le_of_surjective f hf
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr h)) (by rw [map_sub, hxy, sub_self])
  exact (WithBot.add_one_le_iff.mp ((add_le_add_left hs 1).trans hz)).not_ge hd

end SHIGURE.RationalPoint
