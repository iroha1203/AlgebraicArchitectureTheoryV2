import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels

/-! # Recover the native model of the actual mapped middle vertex -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory Opposite TensorRealization

private def modelIsoAtIndex {F : TheorySemantics Index} {X Y : TotalCategory F}
    (e : X ≅ Y) (atSameIndex : X.base = Y.base) :
    cast (congrArg (fun i : Index => (F.obj ⟨op i⟩ : Type _)) atSameIndex) X.fiber ≅ Y.fiber := by
  rcases X with ⟨i, x⟩
  rcases Y with ⟨j, y⟩
  change i = j at atSameIndex
  cases atSameIndex
  have baseId : e.hom.base = 𝟙 i := Subsingleton.elim _ _
  let sameTarget :
      (F.map e.hom.base.op.toLoc).toFunctor.obj y =
        (F.map (𝟙 i).op.toLoc).toFunctor.obj y :=
    congrArg (fun f : i ⟶ i => (F.map f.op.toLoc).toFunctor.obj y) baseId
  exact (TotalEndpointIso.ofIso e).stateIso ≪≫ eqToIso sameTarget ≪≫
    (Cat.Hom.toNatIso (F.mapId ⟨op i⟩)).app y

/-- The actual middle vertex of the computed supported raw coefficient path. -/
abbrev actualPathMiddle :=
  ((changePathsToNerve targetSupport.FullSubcategory 2).obj coefficientPath).of.obj (1 : Fin 3)

private theorem actualPathMiddleIndex : actualPathMiddle.obj.base = index :=
  Subsingleton.elim _ _

private abbrev targetData := RawCompletion.coefficientImage fourScalars fourToTwo sourceData

private def actualPathMiddleFixed :
    FixedRetained.Models chosen contexts sharedNames twoScalars targetData index :=
  cast (congrArg (FixedRetained.Models chosen contexts sharedNames twoScalars targetData)
    actualPathMiddleIndex) actualPathMiddle.obj.fiber

/-- The actual computed vertex's underlying specified model at the original index. -/
def actualPathMiddleModel : Specified.Models context.selected twoScalars :=
  actualPathMiddleFixed.val

/-- The original path comparison itself gives the isomorphism of its native middle models. -/
def actualPathMiddleModelComparison :
    actualPathMiddleModel ≅ (actualCoefficient.obj sourceVertex).obj.fiber.val :=
  (Functor.Fiber.fiberInclusion :
    FixedRetained.Models chosen contexts sharedNames twoScalars targetData index ⥤
      Specified.Models context.selected twoScalars).mapIso
    (modelIsoAtIndex (targetSupport.ι.mapIso coefficientPath_middle_read) actualPathMiddleIndex)

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
