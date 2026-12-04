import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingKernelModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealBoundaryExamples

/-! # Kernel solutions recover the independently specified actual models

The positive point reconstructs both original nonlinear models and the entire
identity change. Its actual fixed object retains the original model on every
algebra. The same constructors recover the original scalar-reduced and
zero-rank models without adding nontriviality or positive-rank assumptions.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingKernelModelExamples

open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingIdealBasicExamples MovingIdealBoundaryExamples LinearPrimitiveBasicExamples

/-- The actual source is constructed only after the complete ideal condition is proved. -/
def recoveredSource : NaturalModel ℤ theory (fun _ => 1) :=
  movingSourceModel validEquations validEquations quadraticBounds quadraticBounds fixedData
    identityPoint identityPoint_kills_ideal

/-- The target is independently constructed from the same complete solution point. -/
def recoveredTarget : NaturalModel ℤ theory (fun _ => 1) :=
  movingTargetModel validEquations validEquations quadraticBounds quadraticBounds fixedData
    identityPoint identityPoint_kills_ideal

/-- The new source constructor retains the entire independently supplied original model. -/
theorem recoveredSource_eq : recoveredSource = model := by
  apply Subtype.ext
  change ((movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ)
    identityPoint).sourceStructure quadraticBounds quadraticBounds fixedData = natural
  dsimp only [identityPoint]
  erw [Equiv.apply_symm_apply, MovingPrimitiveDegenerateExamples.identity_source]

/-- The target constructor recovers the original full model as well. -/
theorem recoveredTarget_eq : recoveredTarget = model := by
  apply Subtype.ext
  change ((movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ)
    identityPoint).targetStructure quadraticBounds quadraticBounds fixedData = natural
  dsimp only [identityPoint]
  erw [Equiv.apply_symm_apply, identity_target]

/-- An actual all-algebra fixed natural change is produced from the full ideal solution. -/
def recoveredChange : FixedNaturalLinearChange (Interpretation.identity theory)
    recoveredSource recoveredTarget fixedData.fixedSorts fixedData.fixedRanks :=
  movingFixedNaturalChange validEquations validEquations quadraticBounds quadraticBounds
    fixedData identityPoint identityPoint_kills_ideal

/-- The entire independently specified identity family, and not only its base-ring values, is recovered. -/
theorem recoveredChange_family : recoveredChange.val.val = identityChange.val := by
  change (movingFixedNaturalChange validEquations validEquations quadraticBounds quadraticBounds
    fixedData identityPoint identityPoint_kills_ideal).val.val = _
  rw [movingFixedNaturalChange_family]
  dsimp only [identityPoint]
  erw [Equiv.apply_symm_apply]
  exact NaturalLinearStateFamily.toNatural_matrices _

/-- The produced original Part I model arrow is identity on every actual carrier. -/
theorem recoveredChange_actual (U : Type) [CommRing U] [Algebra ℤ U]
    (s : SortName) (x : Fin 1 → U) :
    (recoveredChange.val.toModelHom U).hom.onSort s x = x := by
  rw [NaturalLinearPrimitiveChange.toModelHom_apply, recoveredChange_family]
  rfl

/-- The source solution produces a genuine object of the original fixed-data category. -/
def recoveredFixedSource (U : Type) [CommRing U] [Algebra ℤ U] :
    FixedModel theory fixedData.sourceNames
      ((fixedData.data.baseChange (algebraMap ℤ ℤ)).toStructure U) :=
  movingSourceFixedModel validEquations validEquations quadraticBounds quadraticBounds
    fixedData identityPoint identityPoint_kills_ideal U

/-- Imposing the fixed reduct retains the original model and all its original Laws. -/
theorem recoveredFixedSource_model (U : Type) [CommRing U] [Algebra ℤ U] :
    (recoveredFixedSource U).model = model.evaluate U := by
  change recoveredSource.evaluate U = model.evaluate U
  rw [recoveredSource_eq]

/-- The zero-ring kernel solution recovers the independently scalar-reduced original model. -/
theorem zeroRingSource_eq :
    movingSourceModel validEquations validEquations quadraticBounds quadraticBounds fixedData
      zeroRingPoint zeroRingPoint_kills_ideal = model.baseChange (algebraMap ℤ (ZMod 1)) := by
  apply Subtype.ext
  rw [movingSourceModel_val]
  erw [zeroRingPoint_recovers]
  exact MovingPrimitiveDegenerateExamples.zeroRing_source

/-- The rank-zero kernel solution recovers the existing actual model of the unchanged Law. -/
theorem rankZeroSource_eq :
    movingSourceModel validEquations validEquations quadraticBounds quadraticBounds
      MovingPrimitiveDegenerateExamples.rankZeroData
      MovingPrimitiveDegenerateExamples.rankZeroPoint rankZeroPoint_kills_ideal =
      FixedReductDegenerateExamples.rankZeroModel ℤ := by
  apply Subtype.ext
  rw [movingSourceModel_val]
  dsimp only [MovingPrimitiveDegenerateExamples.rankZeroPoint]
  erw [Equiv.apply_symm_apply]
  exact MovingPrimitiveDegenerateExamples.rankZero_source

end SHIGURE.PolynomialRealizations.MovingKernelModelExamples
