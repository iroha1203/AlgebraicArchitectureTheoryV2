import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCoefficientModFourReduction
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples
import Mathlib.RingTheory.Flat.TorsionFree

/-! # The concrete coefficient tower of the original ordinary tensor example -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

/-- Setting 7.1 tower fixture. Residues modulo four provide the intermediate integer algebra for
successive reduction of the tensor chain. -/
abbrev modFourScalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 4)

/-- Setting 7.1 tower fixture. The algebra of residues modulo two gives the common target for direct
reduction and reduction through modulo four. -/
abbrev modTwoScalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 2)

/-- The first coefficient change reduces integers modulo four. -/
def modFour : CommAlgCat.of ℤ ℤ ⟶ modFourScalars :=
  CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 4))

/-- The second coefficient change reduces residues modulo four to residues modulo two. -/
def modFourToTwo : modFourScalars ⟶ modTwoScalars :=
  CommAlgCat.ofHom modFourToModTwo

/-- The two maps compose to the original integral reduction modulo two. -/
theorem coefficientComposite_eq : modFour ≫ modFourToTwo = NativeGateExamples.modTwo := by
  apply CommAlgCat.hom_ext
  exact AlgHom.ext (fun z => modFourToTwo.hom.commutes z)

/-- The first map is nonflat: multiplying by four kills one in the intermediate module. -/
theorem modFour_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro flat
  letI : Module.Flat ℤ (ZMod 4) := flat
  have regular : IsRegular (4 : ℤ) := IsRegular.of_ne_zero (by decide)
  have injective := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 4) regular
  have eq : (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • (0 : ZMod 4) := by decide
  have nonzero : (1 : ZMod 4) ≠ 0 := by decide
  exact nonzero (injective eq)

/-- This actual second coefficient map is also nonflat. -/
theorem modFourToTwo_not_flat :
    letI := modFourToTwo.hom.toRingHom.toAlgebra
    ¬ Module.Flat (ZMod 4) (ZMod 2) :=
  modFourToModTwo_not_flat

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
