import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationOneEdge
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingObservationSortContext
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples

/-! # The original observation path under nonflat and proper declaration transport -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedObservationExample

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory
open ObservationFixture (base chosen data names oneEdgePath)
open ObservationSortContext (sharedNames support)
open SHIGURE.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples (modTwoBase reduction)

/-- The original fixed value sheaf is pulled back to Spec (ℤ/2). -/
abbrev reducedData := Copying.restrictStructure reduction data

/-- Restrict the original path to the two sorts before changing coefficients. -/
def contextThenCoefficient : FixedRawPaths chosen (sharedNames true) (R := op modTwoBase) reducedData 1 :=
  (fixedContextPaths chosen support data 1 ⋙
    fixedCoefficientPaths chosen (sharedNames true) reduction.op (B := reducedData) rfl 1).obj oneEdgePath

/-- Change coefficients on the original path before restricting to the same two sorts. -/
def coefficientThenContext : FixedRawPaths chosen (sharedNames true) (R := op modTwoBase) reducedData 1 :=
  (fixedCoefficientPaths chosen names reduction.op (B := reducedData) rfl 1 ⋙
    fixedContextPaths chosen support reducedData 1).obj oneEdgePath

/-- Both routes end in the same prescribed value structure and compare as whole original paths. -/
def mixedPaths :=
  (fixedCoefficientContextPaths chosen support reduction.op (A := data) (B := reducedData) rfl 1).app
    oneEdgePath

/-- Evaluate the original one-edge observation path with its fixed datum to test mixed transport in
degree one of Theorem 7.7. -/
private abbrev originalSimplex : FixedNerve chosen names (R := op base) data 1 :=
  (fixedRawPathsEquivalence chosen names data 1).functor.obj oneEdgePath

/-- Independently apply the actual native mixed cell to the original evaluated one-edge simplex. -/
def nativeMixed :=
  (fixedNerveAlongInterchange chosen
    (fixedCoefficientContext chosen support reduction.op (A := data) (B := reducedData) rfl) 1).app
    originalSimplex

/-- Recover the two original primitive comparisons and their square from the native mixed edge. -/
def primitiveMixed := fixedNerveLongComparison nativeMixed.hom 0 1 (by decide)

/-- Evaluating the recovered primitive data gives the entire independently transported native square. -/
theorem primitiveMixed_roundtrip :
    fixedRawVerticalIsoEquiv chosen (sharedNames true) reducedData _ _ primitiveMixed =
      eqToIso (fixedNerveRawEdge_arrow _ 0 1 (by decide)) ≪≫
        fixedNerveNativeLongIso nativeMixed.hom 0 1 (by decide) ≪≫
        (eqToIso (fixedNerveRawEdge_arrow _ 0 1 (by decide))).symm :=
  fixedNerveLongComparison_roundtrip nativeMixed.hom 0 1 (by decide)

/-- Two evaluations of one component, with source and target made explicit. -/
structure ComponentEvaluation {C : Type*} [Category* C] (X Y : C) where
  raw : X ≅ Y
  native : X ≅ Y
  agrees : raw = native

/-- Evaluate an equality of natural isomorphisms at the chosen path to compare both component maps
in Theorem 7.7. -/
private def evaluateComponent {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} {α β : F ≅ G} (X : C) (h : α = β) :
    ComponentEvaluation (F.obj X) (G.obj X) :=
  ⟨α.app X, β.app X, congrArg (fun e => e.app X) h⟩

/-- Compare the mixed raw edge to the independently transported native edge
on the same original observation path. The two whole evaluated components
have the same source and target and agree as isomorphisms. -/
def mixedPathsEvaluation :=
  evaluateComponent oneEdgePath
    (fixedCoefficientContextPaths_paste chosen support reduction.op (A := data) (B := reducedData) rfl 1)

/-- The actual primitive edge cannot enter the same proper context when its fixed value name is replaced by the state. -/
theorem rejectsWrongPathSource :
    let X := oneEdgePath.edge 0
    ¬ PreservesSharedTheoryTriangle
      (Theory.ofInterpretation (contextInterpretation (ObservationSortContext.inside X.source)))
      (sharedNames false X.source) (names X.source) :=
  ObservationSortContext.rejectsStateAsValue

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedObservationExample
