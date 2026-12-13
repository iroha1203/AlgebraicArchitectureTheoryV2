import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafMixed
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescentExample

/-! # Recovery and failure on the original pair of framed arithmetic endpoints -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSheafExample

open AlgebraicGeometry CategoryTheory ActualModelExamples SheafPolynomialQuadraticExamples
  SheafPolynomialTwoThreeDescentExamples

/-- Recover the compatible state collapse with its two original arithmetic constraints. -/
def mixedCollapse := arithmeticMixedDescendedObject actualEquations actualEquations
  (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds (Int.castRingHom _)
  (stateEquation 2) (stateEquation 2) localCover arithmeticLocalData arithmeticLocalData
  (Interpretation.identity theory) localPrimitiveChange localMixedCompatible

/-- The full local changes are recovered in the original frames on both D(2) and D(3). -/
theorem mixedCollapse_recovers (i : Fin 2) :
    SheafPolynomialChange.conjugateByModelIso
      (polynomialDescendedLocalModelIso actualEquations (fun _ => 1) quadraticBounds
        localCover localData i).symm
      (polynomialDescendedLocalModelIso actualEquations (fun _ => 1) quadraticBounds
        localCover localData i).symm
      (mixedCollapse.2.2.pullback (localCover.f i)) = localPrimitiveChange i :=
  (arithmeticMixedDescendedObject_recovers_iff actualEquations actualEquations
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds (Int.castRingHom _)
    (stateEquation 2) (stateEquation 2) localCover arithmeticLocalData arithmeticLocalData
    (Interpretation.identity theory) localPrimitiveChange localMixedCompatible
    mixedCollapse.2.2).mpr rfl i

/-- Lawful endpoints alone do not make the mismatched state changes compatible. -/
theorem incompatible_on_same_models :
    ¬ PolynomialMixedCompatible actualEquations actualEquations (fun _ => 1) (fun _ => 1)
      quadraticBounds quadraticBounds localCover arithmeticLocalData.obj arithmeticLocalData.obj
      (Interpretation.identity theory) badLocalPrimitiveChange :=
  badMixed_not_compatible

end SHIGURE.PolynomialRealizations.ArithmeticSheafExample
