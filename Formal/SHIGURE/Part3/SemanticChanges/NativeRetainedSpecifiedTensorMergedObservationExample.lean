import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedSpecifiedTensorMergedObservationModels
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationNames

/-! # The actual specified tensor observation after restriction of the original merged change -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

open CategoryTheory TensorRealization NativeTensorObservation Retained

/-- Use the retained source names over the rationals to evaluate the designated read on both fixed
models in Construction 7.5. -/
private def sourceReduct := RawShared.namesReduct (P := U.selected) sourceReadNames scalars
/-- Use the translated names over the rationals to evaluate the same read directly on the retained
specified target in Construction 7.5. -/
private def targetReduct := RawShared.namesReduct (P := V.selected) targetReadNames scalars

/-- Use the comparison of retained names and the original pullback square to identify the two
observation structures for Construction 7.5. -/
private theorem observation_eq :
    (sourceReduct.obj pulled.val).toTensorStructure =
      (targetReduct.obj Retained.target).toTensorStructure :=
  observationNames_eq_of_pullback (P := U.selected) (Q := V.selected)
    selected sourceReadNames targetReadNames comparison
    (fun r => nomatch r) (fun p => nomatch p) scalars
    (X := pulled.val) (B := Retained.target) originalPullback

/-- The source read uses the output carrier of the original fixed data. -/
private theorem sourceOutput :
    retainedSource.val.obj.carrier false = data.carrier valueSort :=
  fixedObservationOutput (P := U.selected) (data := data)
    names scalars retainedSource (s := false) (r := valueSort) resultName

/-- The pulled-back read uses the output carrier of the original fixed data. -/
private theorem targetOutput :
    pulled.val.obj.carrier false = data.carrier valueSort :=
  fixedObservationOutput (P := U.selected) (data := data)
    names scalars pulled (s := false) (r := valueSort) resultName

/-- The original H gives the designated observation after both proper context restrictions. -/
theorem merged_retained_observation_preserved
    (x : Input (sourceReduct.obj retainedSource.val).toTensorStructure PUnit.unit) :
    transportedRead observation_eq PUnit.unit targetOutput
      (fun p => (horizontal.val.hom.val (sourceReadNames.onSort p.1)).hom (x p)) =
    totalRead (sourceReduct.obj retainedSource.val).toTensorStructure PUnit.unit sourceOutput x :=
  translatedObservationNames_map (P := U.selected) (Q := V.selected) (data := data)
    selected sourceReadNames targetReadNames comparison
    (fun r => nomatch r) (fun p => nomatch p) names scalars
    (A := retainedSource) (X := pulled) (B := Retained.target)
    originalPullback horizontal PUnit.unit (r := valueSort) resultName x

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
