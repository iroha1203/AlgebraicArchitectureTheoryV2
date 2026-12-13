import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticActionMap
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample

/-! # Comparison reconstruction on a nonlinear integral model -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticMovingExample

open CategoryTheory ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples

local notation "F" => arithmeticActionEquivalence validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)
local notation "B" => arithmeticComparisonMap validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)
local notation "U" => arithmeticActionMap validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)

/-- This object of the action groupoid has the independently given quadratic model. -/
def basedPoint : ArithmeticAction validEquations validEquations quadraticBounds quadraticBounds
    fixedData (laws 2) (laws 2) ℤ :=
  (⟨point, endpoints.1⟩ : ArithmeticMovingPoint validEquations validEquations quadraticBounds
    quadraticBounds fixedData (laws 2) (laws 2) ℤ)

/-- Reconstruction after reduction modulo two agrees with reduction of every comparison. -/
theorem reduce_arrow (f : basedPoint ⟶ basedPoint) :
    let g := Algebra.ofId ℤ (ZMod 2)
    (F (ZMod 2)).functor.map ((U g).map f) = (B g).map ((F ℤ).functor.map f) := by
  let g := Algebra.ofId ℤ (ZMod 2)
  exact (F (ZMod 2)).functor.map_preimage ((B g).map ((F ℤ).functor.map f))

/-- Reverse only the state basis at the source. Both fixed sorts and the
whole target retain the original bases. -/
private def stateSign : MovingBasisGroup (fixedData.baseChange (algebraMap ℤ ℤ)) :=
  ⟨⟨fun s => match (s : SortName) with
       | .state => -1
       | .parameter | .value => 1, 1⟩,
    (by intro b; cases b <;> rfl), fun _ => rfl⟩

/-- The original change now has a genuinely different source presentation. -/
private def signedPoint : ArithmeticAction validEquations validEquations quadraticBounds quadraticBounds
    fixedData (laws 2) (laws 2) ℤ :=
  ArithmeticMovingPoint.changeBasis validEquations validEquations quadraticBounds quadraticBounds
    fixedData (laws 2) (laws 2) (S := ℤ) basedPoint stateSign

/-- A comparison with a nonidentity state matrix, between the two presentations. -/
private def signArrow : basedPoint ⟶ signedPoint :=
  InducedCategory.homMk ⟨stateSign, rfl⟩

/-- The source comparison contains the nonidentity integral entry. -/
theorem sign_entry :
    ((F ℤ).functor.map signArrow).hom.sourceIso.inv.matrices .state 0 0 = -1 := by
  rw [arithmeticActionEquivalence_map, NaturalLinearComparison.ofActionWitness_source_inv,
    PolynomialBasisFamily.natural_matrices]
  change ((-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ).val 0 0) = -1
  simp

/-- Reduction of the actual action arrow changes that very entry to one. -/
theorem reduced_sign_entry :
    let g := Algebra.ofId ℤ (ZMod 2)
    ((F (ZMod 2)).functor.map ((U g).map signArrow)).hom.sourceIso.inv.matrices .state 0 0 = 1 := by
  let g := Algebra.ofId ℤ (ZMod 2)
  let a := (F ℤ).functor.map signArrow
  have h := (NaturalLinearComparison.reindex_components
    (MovingFixedData.baseChange_algebraMap validEquations validEquations fixedData g)
    (NaturalLinearComparison.baseChange a.hom g.toRingHom)).2.1
  have e : ((F (ZMod 2)).functor.map ((U g).map signArrow)).hom.sourceIso.inv =
      a.hom.sourceIso.inv.semanticBaseChange g.toRingHom := by
    rw [show (F (ZMod 2)).functor.map ((U g).map signArrow) = (B g).map a from
      (F (ZMod 2)).functor.map_preimage ((B g).map a)]
    exact h
  dsimp only
  rw [e, NaturalLinearStateFamily.matrices_semanticBaseChange]
  change g (((F ℤ).functor.map signArrow).hom.sourceIso.inv.matrices .state 0 0) = 1
  rw [sign_entry, map_neg, map_one]
  decide

/-- A failure of the target Law prevents the original point entering the groupoid. -/
theorem cannot_recover_bad_target
    (p : ArithmeticBased validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ) :
    (arithmeticBasedObject validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ p).point ≠ point := by
  let q : ArithmeticMovingPoint validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ := p
  change q.val ≠ point
  intro h
  apply endpoints.2.2
  rw [← h]
  exact q.property

end SHIGURE.PolynomialRealizations.ArithmeticMovingExample
