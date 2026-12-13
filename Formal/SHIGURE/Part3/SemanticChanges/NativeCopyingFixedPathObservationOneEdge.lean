import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationExamples

/-! # The same original designated change as a native one-edge path -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory
open NativeSetFixedTheory (DesignatedObservation)
open SHIGURE.ConstrainedChanges

/-- Use the evaluated endpoints and identity comparisons to place a given raw witness in degree one
of Theorem 7.7. -/
private def singletonPath {C E : Type*} [Category* C] [Groupoid E]
    {F : E ⥤ ChangeGroupoid C} (e : E) : GeneralChangePath F 1 where
  vertex := Fin.cases (Core.mk (F.obj e).of.left) (fun _ => Core.mk (F.obj e).of.right)
  edge _ := e
  sourceIso k := by
    have zero : k = 0 := Subsingleton.elim _ _
    subst k
    exact Iso.refl _
  targetIso k := by
    have zero : k = 0 := Subsingleton.elim _ _
    subst k
    exact Iso.refl _

/-- The original raw H has the length-one path with its actual two endpoints. -/
def oneEdgePath : FixedRawPaths chosen names (R := op base) data 1 :=
  singletonPath (F := fixedRawEvaluation chosen names data) original

/-- The designated sixth equation holds for the edge of the actual one-edge path. -/
theorem oneEdgePath_observes :
    FixedObservationEquation (selectedObservation true) (selectedObservation true)
      pulled endpoint
      (DesignatedObservation.copyingState_eq (coherent.compatible original.theoryArrow original.shared))
      original.totalHom.fiber :=
  fixedRawPath_observeEdge coherent oneEdgePath 0

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture
