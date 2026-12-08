import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeExample

/-! # Actual fixed specified coefficient transport before specializing to the residue algebras -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

/-- The specified native coefficient functor with its whole admissible fixed datum. -/
noncomputable def coefficient {R S : CommAlgCat.{0} ℤ} (b : R ⟶ S)
    (data : AdmissibleDiagrams R NativeGateExamples.fixedSignature) :
    Fixed R data ⥤ Fixed S ((admissibleDataChange b).obj data) :=
  fixedTotalCoefficientChange theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) b data

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
