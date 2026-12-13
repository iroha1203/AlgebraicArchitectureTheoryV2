import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafLocalization

/-! # Actual arithmetic descent of the state collapse in two different frames -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSheafExample

open AlgebraicGeometry CategoryTheory ActualModelExamples SheafPolynomialQuadraticExamples
  SheafPolynomialTwoThreeDescentExamples

/-- Use one arithmetic Law in the original nonempty equation theory. -/
def stateEquation (n : ℤ) (_ : Unit) : ArithmeticEquation ℤ signature :=
  ⟨[.state], .state, law n⟩

/-- The independently reframed local models detect precisely the global condition. -/
theorem localData_iff (n : ℤ) :
    arithmeticLocalProperty actualEquations (fun _ => 1) quadraticBounds
      (Int.castRingHom _) (stateEquation n) localCover localData ↔
      globalModel.str.SatisfiesLaw (Int.castRingHom _) (law n) := by
  have test (i : Fin 2) := SheafPolynomialModel.satisfiesLaw_iff_iso (localModelIso i)
    ((localMap i).appTop.hom.comp (Int.castRingHom _)) (law n)
  rw [globalModel.str.satisfiesLaw_iff_cover (Int.castRingHom _) localCover (law n)
    (globalModel.carrierRank .state).1.quasiCoherent]
  exact ⟨fun h i => (test i).mpr (h i ()), fun h i _ => (test i).mp (h i)⟩

/-- The original family and its transitions meet the additional Law on both members. -/
def arithmeticLocalData :
    (arithmeticLocalProperty actualEquations (fun _ => 1) quadraticBounds
      (Int.castRingHom _) (stateEquation 2) localCover).FullSubcategory :=
  ⟨localData, (localData_iff 2).mpr ((quadratic_law_iff 2).mpr positive)⟩

/-- The very same local datum fails the different coefficient condition. -/
theorem bad_local_data :
    ¬ arithmeticLocalProperty actualEquations (fun _ => 1) quadraticBounds
      (Int.castRingHom _) (stateEquation 1) localCover localData :=
  fun h => negative ((quadratic_law_iff 1).mp ((localData_iff 1).mp h))

/-- The possibly noninvertible state arrow has no extra comparison requirements. -/
def arithmeticCollapse : arithmeticLocalData ⟶ arithmeticLocalData :=
  ObjectProperty.homMk localCollapse

/-- The recovered map restricts to the entire original local collapse up to the counit. -/
theorem arithmeticCollapse_recovers :
    let F := arithmeticDescentEquivalence actualEquations (fun _ => 1) quadraticBounds
      (Int.castRingHom _) (stateEquation 2) localCover
    (F.functor.map (F.inverse.map arithmeticCollapse)).hom ≫
        (F.counitIso.app arithmeticLocalData).hom.hom =
      (F.counitIso.app arithmeticLocalData).hom.hom ≫ localCollapse := by
  let F := arithmeticDescentEquivalence actualEquations (fun _ => 1) quadraticBounds
    (Int.castRingHom _) (stateEquation 2) localCover
  exact congrArg (fun f => f.hom) (F.counitIso.hom.naturality arithmeticCollapse)

end SHIGURE.PolynomialRealizations.ArithmeticSheafExample
