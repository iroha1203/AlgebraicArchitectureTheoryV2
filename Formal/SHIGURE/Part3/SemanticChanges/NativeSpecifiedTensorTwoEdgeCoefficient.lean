import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficientScalars
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficientAction

/-! # Successive and direct residue changes of the original fixed specified chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

/-- The entire original admissible datum extended to characteristic four. -/
noncomputable def fourData : AdmissibleDiagrams fourScalars NativeGateExamples.fixedSignature :=
  (admissibleDataChange toFour).obj (sharedData scalars)

/-- Theorem 7.7 specified fixture. Apply admissible data change from residues modulo four to
residues modulo two for comparison with direct reduction. -/
noncomputable def stepwiseData : AdmissibleDiagrams twoScalars NativeGateExamples.fixedSignature :=
  (admissibleDataChange fourToTwo).obj fourData

/-- The original admissible datum under the composite reduction. -/
noncomputable def directData : AdmissibleDiagrams twoScalars NativeGateExamples.fixedSignature :=
  (admissibleDataChange (toFour ≫ fourToTwo)).obj (sharedData scalars)

/-- Both native coefficient functors act on the whole original fixed model. -/
noncomputable def stepwiseCoefficient : OriginalFixed ⥤ Fixed twoScalars stepwiseData :=
  coefficient toFour (sharedData scalars) ⋙ coefficient fourToTwo fourData

/-- The composite reduction acts directly on the whole original fixed model. -/
noncomputable def directCoefficient : OriginalFixed ⥤ Fixed twoScalars directData :=
  coefficient (toFour ≫ fourToTwo) (sharedData scalars)

/-- The same original two-edge chain in the whole fixed fiber after both reductions. -/
noncomputable def stepwiseChain : ChangeNerveGroupoid (Fixed twoScalars stepwiseData) 2 :=
  (changeNerveMap stepwiseCoefficient 2).obj originalChain

/-- The same original two-edge chain in the whole fixed fiber under direct reduction. -/
noncomputable def directChain : ChangeNerveGroupoid (Fixed twoScalars directData) 2 :=
  (changeNerveMap directCoefficient 2).obj originalChain

/-- Read an image edge from the original edge equation before substituting native categories. -/
private theorem map_edge_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2) (i j : Fin 3) (h : i ≤ j)
    {f : X.of.obj i ⟶ X.of.obj j} (eq : changeNerveEdge X i j h = f) :
    changeNerveEdge ((changeNerveMap F 2).obj X) i j h = F.map f :=
  (changeNerveMap_edge F X i j h).trans (congrArg (fun g => F.map g) eq)

/-- Successive transport acts on both original specified edges and on their actual total composite. -/
theorem stepwise_edges :
    changeNerveEdge stepwiseChain 0 1 (by decide) = stepwiseCoefficient.map (originalEdge 3) ∧
    changeNerveEdge stepwiseChain 1 2 (by decide) = stepwiseCoefficient.map (originalEdge 5) ∧
    changeNerveEdge stepwiseChain 0 2 (by decide) =
      stepwiseCoefficient.map (originalEdge 3 ≫ originalEdge 5) :=
  ⟨map_edge_eq stepwiseCoefficient originalChain 0 1 (by decide) originalChain_adjacent.1,
    map_edge_eq stepwiseCoefficient originalChain 1 2 (by decide) originalChain_adjacent.2,
    map_edge_eq stepwiseCoefficient originalChain 0 2 (by decide) originalChain_long⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
