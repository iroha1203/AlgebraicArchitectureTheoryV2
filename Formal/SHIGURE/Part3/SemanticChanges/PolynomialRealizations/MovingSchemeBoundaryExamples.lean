import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSchemeBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointBoundaryExamples

/-! # Actual moving scheme points over zero rings and in rank zero

Proposition 7.9's affine correspondence retains independently specified actual
models, their full natural change, and their fixed objects on every algebra.
Reduction modulo two uses semantic transport of the original input directly.
-/
noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingSchemeBoundaryExamples
open CategoryTheory ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingIdealBoundaryExamples MovingPointBoundaryExamples MovingPrimitiveDegenerateExamples
  MovingSchemeBasicExamples MovingPointBasicExamples
/-- The independent zero-ring solution gives a genuine point of the relative spectrum. -/
def zeroRingSchemePoint :
    specOver (ZMod 1) ⟶ movingScheme validEquations validEquations
      quadraticBounds quadraticBounds fixedData := specOverMap zeroRingQuotientPoint
/-- Proposition 7.9 recovers the entire original scalar-reduced source model. -/
theorem zeroRingSchemePoint_source :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingSchemePoint).source =
        model.baseChange (algebraMap ℤ (ZMod 1)) := by
  dsimp only [zeroRingSchemePoint]
  rw [affineMovingPointEquiv_specOverMap, zeroRingQuotientPoint_source]
/-- The zero-ring scheme point also recovers the independent entire target model. -/
theorem zeroRingSchemePoint_target :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingSchemePoint).target =
        model.baseChange (algebraMap ℤ (ZMod 1)) := by
  dsimp only [zeroRingSchemePoint]
  rw [affineMovingPointEquiv_specOverMap]
  apply Subtype.ext
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingQuotientPoint)).target.val = _
  dsimp only [zeroRingQuotientPoint]
  rw [Equiv.apply_symm_apply]
  change (movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData (ZMod 1)
    zeroRingPoint).targetStructure quadraticBounds quadraticBounds fixedData = _
  rw [zeroRingPoint_recovers]
  exact zeroRing_source
/-- The complete zero-ring H is the independently reduced original matrix family. -/
theorem zeroRingSchemePoint_change_family :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingSchemePoint).change.val.val =
        zeroRingRawPoint.2.2.val.toNatural := by
  dsimp only [zeroRingSchemePoint]
  rw [affineMovingPointEquiv_specOverMap]
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingQuotientPoint)).change.val.val = _
  dsimp only [zeroRingQuotientPoint]
  rw [Equiv.apply_symm_apply]
  change (movingFixedNaturalChange validEquations validEquations quadraticBounds quadraticBounds
    fixedData zeroRingPoint zeroRingPoint_kills_ideal).val.val = _
  rw [movingFixedNaturalChange_family]; erw [zeroRingPoint_recovers]
/-- The recovered fixed object keeps the original actual model on every zero-ring algebra. -/
theorem zeroRingSchemePoint_fixed_model (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    ((affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingSchemePoint).sourceFixedModel U).model =
        (model.baseChange (algebraMap ℤ (ZMod 1))).evaluate U := by
  rw [MovingSemanticPoint.sourceFixedModel_model, zeroRingSchemePoint_source]
/-- Every actual recovered zero-ring source has the whole prescribed reduct. -/
theorem zeroRingSchemePoint_source_reduct (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    fixedData.sourceNames.val.restrict
      (((affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
        fixedData (ZMod 1) zeroRingSchemePoint).source).evaluate U).obj =
          (fixedData.data.baseChange (algebraMap ℤ (ZMod 1))).toStructure U :=
  (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (ZMod 1) zeroRingSchemePoint).sourceFixed U
/-- The independent rank-zero solution determines a point of its relative spectrum. -/
def rankZeroSchemePoint :
    specOver ℤ ⟶ movingScheme validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData := specOverMap rankZeroQuotientPoint
/-- Proposition 7.9 recovers the independently supplied actual model of the unchanged Law. -/
theorem rankZeroSchemePoint_source :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroSchemePoint).source =
        FixedReductDegenerateExamples.rankZeroModel ℤ := by
  dsimp only [rankZeroSchemePoint]
  rw [affineMovingPointEquiv_specOverMap, rankZeroQuotientPoint_source]
/-- The rank-zero scheme point recovers the independently specified whole target model. -/
theorem rankZeroSchemePoint_target :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroSchemePoint).target =
        FixedReductDegenerateExamples.rankZeroModel ℤ := by
  dsimp only [rankZeroSchemePoint]
  rw [affineMovingPointEquiv_specOverMap]
  apply Subtype.ext
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    rankZeroData (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroQuotientPoint)).target.val = _
  dsimp only [rankZeroQuotientPoint]
  rw [Equiv.apply_symm_apply]
  change (movingAmbientPointEquiv quadraticBounds quadraticBounds rankZeroData ℤ
    rankZeroPoint).targetStructure quadraticBounds quadraticBounds rankZeroData = _
  dsimp only [rankZeroPoint]
  rw [Equiv.apply_symm_apply]
  exact rankZero_source
/-- The entire natural rank-zero H, over all algebras, is the independent empty matrix family. -/
theorem rankZeroSchemePoint_change_family :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroSchemePoint).change.val.val =
        rankZeroRawPoint.2.2.val.toNatural := by
  dsimp only [rankZeroSchemePoint]
  rw [affineMovingPointEquiv_specOverMap]
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    rankZeroData (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroQuotientPoint)).change.val.val = _
  dsimp only [rankZeroQuotientPoint]
  rw [Equiv.apply_symm_apply]
  change (movingFixedNaturalChange validEquations validEquations quadraticBounds quadraticBounds
    rankZeroData rankZeroPoint rankZeroPoint_kills_ideal).val.val = _
  rw [movingFixedNaturalChange_family]
  dsimp only [rankZeroPoint]
  erw [Equiv.apply_symm_apply]
/-- The actual rank-zero fixed object retains the original model on every integer algebra. -/
theorem rankZeroSchemePoint_fixed_model (U : Type) [CommRing U] [Algebra ℤ U] :
    ((affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      rankZeroData ℤ rankZeroSchemePoint).sourceFixedModel U).model =
        (FixedReductDegenerateExamples.rankZeroModel ℤ).evaluate U := by
  rw [MovingSemanticPoint.sourceFixedModel_model, rankZeroSchemePoint_source]
/-- The actual full reduct is retained in rank zero on every integer algebra. -/
theorem rankZeroSchemePoint_source_reduct (U : Type) [CommRing U] [Algebra ℤ U] :
    rankZeroData.sourceNames.val.restrict
      (((affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
        rankZeroData ℤ rankZeroSchemePoint).source).evaluate U).obj =
          (rankZeroData.data.baseChange (algebraMap ℤ ℤ)).toStructure U :=
  (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
    rankZeroData ℤ rankZeroSchemePoint).sourceFixed U
/-- Nonflat reduction modulo two precomposes the actual scheme point and transports original data. -/
theorem modTwo_scheme_naturality :
    affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 2) (specOverMap (Algebra.ofId ℤ (ZMod 2)) ≫ identitySchemePoint) =
        identityTestPoint.mapTestAlgebra validEquations validEquations quadraticBounds quadraticBounds
          fixedData (Algebra.ofId ℤ (ZMod 2)) := by
  rw [affineMovingPointEquiv_natural, identitySchemePoint_recovers]

end SHIGURE.PolynomialRealizations.MovingSchemeBoundaryExamples
