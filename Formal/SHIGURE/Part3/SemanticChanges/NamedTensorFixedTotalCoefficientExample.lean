import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientExampleData
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientOriginalReadout
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientPseudofunctor

/-! # The actual fixed total coefficient unit and tower on the original integral model and change -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.TotalCoefficientFixture

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate RawTwoEdge

/-- Use the integral root and shared interpretation witnesses to test the coefficient unit of
Setting 7.1 on the original Tensor change. -/
private noncomputable abbrev coefficientUnit :=
  rootedTotalCoefficientUnit theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
    sharedData integral

/-- Use the reductions modulo four and then two to test naturality of the Setting 7.1 compositor on
the refixed arrow. -/
private noncomputable abbrev coefficientTower :=
  rootedTotalCoefficientTower theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
    sharedData reduceFour reduceTwo

/-- On the same original whole total model, both comparisons read as the
original native unit and the original native nonflat tower. -/
theorem original_total_coefficient_readout :
    type_of% (And.intro
      (rootedTotalCoefficientUnit_original theories.{0} names (@representative) (@representative_eq)
        (@sharedWitness) sharedData integral modelAtRoot originalModelIso)
      (rootedTotalCoefficientTower_original theories.{0} names (@representative) (@representative_eq)
        (@sharedWitness) sharedData reduceFour reduceTwo modelAtRoot originalModelIso)) :=
  ⟨rootedTotalCoefficientUnit_original theories.{0} names (@representative) (@representative_eq)
      (@sharedWitness) sharedData integral modelAtRoot originalModelIso,
    rootedTotalCoefficientTower_original theories.{0} names (@representative) (@representative_eq)
      (@sharedWitness) sharedData reduceFour reduceTwo modelAtRoot originalModelIso⟩

/-- The same fixed unit and tower are natural on the whole original change
at the integral datum. -/
theorem original_total_coefficient_naturality :
    type_of% (And.intro change_at_root_original
      (And.intro (coefficientUnit.hom.naturality changeAtRoot)
        (coefficientTower.hom.naturality changeAtRoot))) :=
  ⟨change_at_root_original, coefficientUnit.hom.naturality changeAtRoot,
    coefficientTower.hom.naturality changeAtRoot⟩

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.TotalCoefficientFixture
