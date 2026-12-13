import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgeContext
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeCoefficientScalars

/-! # Two original noninvertible retained states under mod four to mod two -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges

/-- The raw datum is read from the original parametrized fixed shared model at mod four. -/
abbrev sourceData := (sharedData fourScalars).obj

/-- The retained source is the original model with its marked unary read. -/
def sourceModel : FixedRetained.Models chosen contexts sharedNames fourScalars sourceData index :=
  (toRetained fourScalars).obj (fixedReadModel fourScalars)

/-- The actual two independent states retain the same linear families on all original sorts. -/
def sourceState (a : fourScalars) : sourceModel ⟶ sourceModel :=
  (toRetained fourScalars).map (fixedReadState fourScalars a)

/-- The two states collapse the original free false carrier. -/
theorem sourceState_collapses (a : fourScalars) :
    ¬ Function.Injective (((sourceState a).val.hom.val (some false)).hom) := by
  change ¬ Function.Injective (fun x : fourScalars => (0 : fourScalars) • x)
  intro inj
  have bad : (0 : fourScalars) = 1 :=
    inj (by simp : (0 : fourScalars) • (0 : fourScalars) = (0 : fourScalars) • 1)
  exact (show (0 : ZMod 4) ≠ 1 by decide) bad

/-- The actual retained fixed total, over exactly the original raw shared datum. -/
abbrev SourceTotal :=
  FixedRetained.Total chosen contexts sharedNames (@kept) (@sharedTrees) (@keptRelations)
    (@keptPartials) fourScalars sourceData

/-- Theorem 7.7 marked example. Pair the retained source model with its theory index to start the
two noninvertible total changes. -/
def sourceVertex : SourceTotal := ⟨index, sourceModel⟩

/-- The actual original total arrow, with the canonical comparison at the original index. -/
def sourceEdge (a : fourScalars) : sourceVertex ⟶ sourceVertex :=
  NativeFixedReduct.verticalArrow
    (FixedRetained.rows chosen contexts sharedNames (@kept) (@sharedTrees)
      (@keptRelations) (@keptPartials) fourScalars sourceData) index (sourceState a)

/-- Package any composable pair as a two-simplex to exhibit the marked noninvertible edges in
Theorem 7.7. -/
private def twoEdges {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : ChangeNerveGroupoid C 2 :=
  ⟨ComposableArrows.mk₂ f g⟩

/-- Read the two successor arrows of this simplex to verify the original marked pair before
transport in Theorem 7.7. -/
private theorem twoEdges_adjacent {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeNerveEdge (twoEdges f g) 0 1 (by decide) = f ∧
      changeNerveEdge (twoEdges f g) 1 2 (by decide) = g := ⟨rfl, rfl⟩

/-- The two claimed inputs are exactly the original states with scale three and scale five. -/
def originalChain : ChangeNerveGroupoid SourceTotal 2 :=
  twoEdges (sourceEdge 3) (sourceEdge 5)

/-- The two adjacent arrows of the original chain are the given native maps. -/
theorem originalChain_adjacent :
    changeNerveEdge originalChain 0 1 (by decide) = sourceEdge 3 ∧
      changeNerveEdge originalChain 1 2 (by decide) = sourceEdge 5 :=
  twoEdges_adjacent (sourceEdge 3) (sourceEdge 5)

/-- The original marked model is the middle vertex of the actual chain. -/
theorem originalChain_middle : originalChain.of.obj (1 : Fin 3) = sourceVertex := rfl

/-- Use the shared derivations and retained relation and partial names modulo four to recover a raw
path from the chain in Theorem 7.7. -/
private def sourcePresentation :=
  FixedRetained.rawPathsEquivalence chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData 2

/-- Recover the complete original witnessed raw path from its two original total arrows. -/
def originalPath : FixedRetained.RawPaths chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData 2 :=
  sourcePresentation.inverse.obj originalChain

/-- The complete coefficient image is computed by the owning supported raw path functor. -/
def coefficientPath :=
  (RawCompletion.supportedCoefficientPaths chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo 2).obj originalPath

/-- The native coefficient functor on the original marked two-edge example. -/
abbrev actualCoefficient :=
  RawCompletion.originalSupportedCoefficientChange chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo

/-- The target objects whose retained datum admits coefficients at the original ring. -/
abbrev targetSupport :=
  RawCompletion.originallyAdmitted chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData
    (RawCompletion.coefficientImage fourScalars fourToTwo sourceData)

/-- The real path image evaluates to the actual coefficient images of both original θ maps,
with all vertices and arrow comparisons in their one common supported target. -/
def coefficientPath_read :
    (changePathsToNerve targetSupport.FullSubcategory 2).obj coefficientPath ≅
      (changeNerveMap actualCoefficient 2).obj originalChain :=
  (RawCompletion.supportedCoefficientPaths_evaluation chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo 2).app originalPath ≪≫
    (changeNerveMap actualCoefficient 2).mapIso (sourcePresentation.counitIso.app originalChain)

/-- This is the actual middle comparison supplied by the raw path coefficient image. -/
def coefficientPath_middle_read :
    ((changePathsToNerve targetSupport.FullSubcategory 2).obj coefficientPath).of.obj (1 : Fin 3) ≅
      actualCoefficient.obj sourceVertex :=
  coefficientPath_read.hom.iso.app (1 : Fin 3) ≪≫
    actualCoefficient.mapIso (eqToIso originalChain_middle)

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
