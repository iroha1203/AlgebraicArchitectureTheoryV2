import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicResolution

/-! # Testing the sign and image of the dyadic relations -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating

namespace Test

/-- At the first step twice the second generator equals the first
modulo the image of the relation map. -/
theorem initial : e ℤ 0 - (2 : ℤ) • e ℤ 1 ∈ LinearMap.range (b ℤ) :=
  ⟨e ℤ 0,relation ℤ 0⟩

/-- A generator by itself cannot be a relation. -/
theorem not_relation : e ℤ 0 ∉ LinearMap.range (b ℤ) := by
  intro h
  have k := (Dyadic.exact _).mpr h
  rw [fraction_e,pow_zero] at k
  exact one_ne_zero k

end Test

end SHIGURE.Dyadic
