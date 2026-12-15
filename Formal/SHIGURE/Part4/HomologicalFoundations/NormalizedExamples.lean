import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedTor
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExamples

/-!
# Two algebra intersections over the integers (C.3)

Keep the first quotient fixed. Replacing the second algebra by its
reduction modulo two changes the homology in degree one.
-/

namespace SHIGURE.PolynomialResolution
open CategoryTheory CategoryTheory.Limits DerivedTensor

/-- With the base as second algebra all positive homology vanishes. -/
theorem intersection_int_zero (n : ℕ) :
    IsZero ((intersectionComplex (CommAlgCat.of ℤ (ZMod 2))
      (CommAlgCat.of ℤ ℤ)).homology (n+1)) := by
  letI : Module.Flat ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Flat ℤ ℤ)
  exact (tor_flat (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) n).of_iso
    (intersectionTor _ _ _)

/-- Self-intersection of the mod-two quotient has nonzero first homology,
as detected by the connecting morphism of the coefficient sequence. -/
theorem intersection_modTwo_nonzero :
    ¬ IsZero ((intersectionComplex (CommAlgCat.of ℤ (ZMod 2))
      (CommAlgCat.of ℤ (ZMod 2))).homology 1) := by
  intro h
  have hz := h.of_iso (intersectionTor (CommAlgCat.of ℤ (ZMod 2))
    (CommAlgCat.of ℤ (ZMod 2)) 1).symm
  exact connecting_modTwo_ne_zero (hz.eq_of_src _ _)

end SHIGURE.PolynomialResolution
