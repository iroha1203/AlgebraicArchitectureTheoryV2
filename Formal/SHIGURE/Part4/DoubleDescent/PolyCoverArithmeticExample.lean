import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverExample
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescentExample

/-! # Testing the recovered model on the integer localization charts -/

noncomputable section
namespace SHIGURE.PolyCover.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SheafPolynomialQuadraticExamples ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open ArithmeticSheafExample

/-- On the same underlying pair, changing one scalar can change admissibility. -/
theorem local_contrast :
    localLaws actualEquations (fun _ => 1) quadraticBounds localCover (Int.castRingHom _)
      (stateEquation 2) framedPair ∧
    ¬ localLaws actualEquations (fun _ => 1) quadraticBounds localCover (Int.castRingHom _)
      (stateEquation 1) framedPair :=
  ⟨arithmeticLocalData.property, bad_local_data⟩

/-- Recovery from the pair itself detects the scalar condition for every
integer, independently of the two choices of basis. -/
theorem recovered_iff (n : ℤ) :
    arithmeticModelProperty actualEquations (fun _ => 1) quadraticBounds (Int.castRingHom _)
      (stateEquation n) (global actualEquations (fun _ => 1) quadraticBounds localCover framedPair) ↔
      globalModel.str.SatisfiesLaw (Int.castRingHom _) (law n) :=
  (global_iff actualEquations (fun _ => 1) quadraticBounds localCover (Int.castRingHom _)
    (stateEquation n) framedPair).trans (localData_iff n)

end SHIGURE.PolyCover.Example
