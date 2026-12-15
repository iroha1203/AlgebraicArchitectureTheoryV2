import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorComplex
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExamples
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Flat scalar extension can kill positive Tor (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory
open scoped nonZeroDivisors

/-- The first Tor for reduction modulo two is nonzero, but after flat
base change to the rationals it vanishes. Thus the comparison does not
require the scalar extension functor to reflect vanishing. -/
theorem rational_example :
    let X := ModuleCat.of ℤ (ZMod 2)
    ¬ Limits.IsZero (tor X X 1) ∧
      Limits.IsZero ((extend ℤ ℚ).obj (tor X X 1)) := by
  intro X
  constructor
  · intro hz
    exact connecting_modTwo_ne_zero (hz.eq_of_src _ _)
  · letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
    exact (torChange ℚ (resolution X) X 1).isZero_iff.mpr (tor_flat _ _ 0)

end SHIGURE.DerivedTensor.FlatChange
