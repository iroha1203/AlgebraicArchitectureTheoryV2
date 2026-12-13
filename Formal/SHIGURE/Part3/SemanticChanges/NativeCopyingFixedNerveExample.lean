import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedHorizontalSections
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeExamples

/-! # Two actual composable noninjective Copying changes with the same fixed value sheaf -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedChosenComparisonFixture

/-- The source model with its prescribed fixed-value reduct. -/
abbrev fixedSourceObj : FixedTotal chosen names valueData := ⟨source, sourceReduct⟩

/-- The target model with the same prescribed fixed-value reduct. -/
abbrev fixedTargetObj : FixedTotal chosen names valueData := ⟨target, targetReduct⟩

/-- The identity test of the original integer base scheme. -/
abbrev nerveTest := Over.mk (𝟙 base)

/-- The variable state sort on which both original arrows collapse sections. -/
abbrev stateSort : selectedTheory.signature.SortType := ⟨false, Set.mem_univ _⟩

/-- Use primitive preservation in the target model to make the state collapse an endomorphism for
the second edge of Theorem 7.7. -/
private def restrictCollapse : model false false ⟶ model false false :=
  ObjectProperty.homMk {
    onSort := collapse
    total_comm _ _ := rfl
    relation_mem _ _ _ := Or.inr rfl
    partial_mem _ _ _ := Or.inr rfl
    partial_comm _ _ := rfl
    quantity_comm _ _ := rfl }

/-- Realize the target collapse in Copying so the second noninjective edge of Theorem 7.7 starts at
the first edge's target. -/
private def targetCollapse : targetModel ⟶ targetModel :=
  realize.map restrictCollapse

/-- The underlying native total arrow of the second fixed edge. -/
def secondTotal : target ⟶ target :=
  includeFiber.map targetCollapse

/-- The identity theory arrow and sectionwise identity on the value sort let the second collapse
enter the fixed chain in Theorem 7.7. -/
private theorem secondFixed : FixedHorizontal chosen names secondTotal := by
  refine ⟨SharedTheoryArrow.id chosen names point, ?_⟩
  intro s
  refine ⟨rfl, ?_⟩
  ext Q x
  exact horizontalSection_include (U := ctx) (R := op base) chosen point targetCollapse valueSort Q x

/-- The original noninjective horizontal arrow is the first edge. -/
def firstEdge : fixedSourceObj ⟶ fixedTargetObj :=
  FixedTotal.homMk wholeHom fixedOriginal.fixed

/-- A second actual noninjective horizontal arrow collapses only the
variable state of the same intermediate model. -/
def secondEdge : fixedTargetObj ⟶ fixedTargetObj :=
  FixedTotal.homMk secondTotal secondFixed

/-- The two original allowable maps form an actual nerve simplex. -/
def twoEdgeChain : FixedNerve chosen names valueData 2 :=
  ⟨ComposableArrows.mk₂ firstEdge secondEdge⟩

/-- Given raw witnesses evaluating to every successor arrow, use the endpoint equalities as the
gluing isomorphisms in Theorem 7.7. -/
private def originalPathFromEdges {C E : Type*} [Category* C] [Groupoid E]
    {F : E ⥤ ChangeGroupoid C} {n : ℕ} (X : ChangeNerveGroupoid C n) (edge : Fin n → E)
    (reads : ∀ i, (F.obj (edge i)).of =
      Arrow.mk (changeNerveEdge X i.castSucc i.succ (by exact Nat.le_succ i.val))) :
    SHIGURE.ConstrainedChanges.GeneralChangePath F n where
  vertex i := Core.mk (X.of.obj i)
  edge := edge
  sourceIso i := eqToIso (congrArg Comma.left (reads i)).symm
  targetIso i := eqToIso (congrArg Comma.right (reads i))

/-- For equal arrows, cancel the two endpoint transports to recover the original map in the path
reconstruction of Theorem 7.7. -/
private theorem arrow_hom_of_readback {C : Type*} [Category* C] {A B : Arrow C}
    (same : A = B) :
    eqToHom (congrArg Comma.left same).symm ≫ A.hom ≫
      eqToHom (congrArg Comma.right same) = B.hom := by
  cases same
  simp

/-- Use each witness's evaluation equality to verify that reconstruction preserves the specified
adjacent edge in Theorem 7.7. -/
private theorem originalPathFromEdges_adjacent {C E : Type*} [Category* C] [Groupoid E]
    {F : E ⥤ ChangeGroupoid C} {n : ℕ} (X : ChangeNerveGroupoid C n) (edge : Fin n → E)
    (reads : ∀ i, (F.obj (edge i)).of =
      Arrow.mk (changeNerveEdge X i.castSucc i.succ (by exact Nat.le_succ i.val))) (i : Fin n) :
    (originalPathFromEdges X edge reads).adjacent i =
      changeNerveEdge X i.castSucc i.succ (by exact Nat.le_succ i.val) := by
  dsimp only [originalPathFromEdges, SHIGURE.ConstrainedChanges.GeneralChangePath.adjacent]
  exact arrow_hom_of_readback (reads i)

/-- Extract the raw fixed presentation of either adjacent edge from the two-step Copying chain for
Theorem 7.7. -/
private def rawAdjacent (i : Fin 2) : FixedRawChange chosen names valueData :=
  fixedNerveRawEdge twoEdgeChain i.castSucc i.succ (by exact Nat.le_succ i.val)

/-- Evaluate each extracted presentation to supply the arrow equalities needed to build the
witnessed path in Theorem 7.7. -/
private theorem rawAdjacent_reads (i : Fin 2) :
    ((fixedRawEvaluation chosen names valueData).obj (rawAdjacent i)).of =
      Arrow.mk (changeNerveEdge twoEdgeChain i.castSucc i.succ (by exact Nat.le_succ i.val)) :=
  fixedNerveRawEdge_arrow twoEdgeChain i.castSucc i.succ (by exact Nat.le_succ i.val)

/-- The two original raw edges with their actual intermediate identifications
are formed directly from their original fixed comparison readbacks. -/
def twoOriginalPath : FixedRawPaths chosen names valueData 2 :=
  originalPathFromEdges (F := fixedRawEvaluation chosen names valueData)
    twoEdgeChain rawAdjacent rawAdjacent_reads

/-- The explicit path adjustments read exactly the original two native edges. -/
theorem twoOriginalPath_adjacent (i : Fin 2) :
    twoOriginalPath.adjacent i =
      changeNerveEdge twoEdgeChain i.castSucc i.succ (by exact Nat.le_succ i.val) :=
  originalPathFromEdges_adjacent (F := fixedRawEvaluation chosen names valueData)
    twoEdgeChain rawAdjacent rawAdjacent_reads i

/-- At the state sort the first map is the original noninjective collapse. -/
theorem firstSection (x : LocallyConstant base Bool) :
    horizontalSection chosen wholeHom stateSort (op nerveTest) x =
      Copying.nativeState base nerveTest false := by
  have h := congrArg (fun f : Copying.constantCarrier base Bool ⟶ Copying.constantCarrier base Bool =>
    f.val.app (op nerveTest) x) (originalH stateSort)
  rw [positive_onSort] at h
  exact h.trans (LocallyConstant.ext fun _ => rfl)

/-- At the same sort the second map is also a collapse on actual sections. -/
theorem secondSection (x : LocallyConstant base Bool) :
    horizontalSection chosen secondTotal stateSort (op nerveTest) x =
      Copying.nativeState base nerveTest false :=
  (horizontalSection_include (U := ctx) (R := op base) chosen point targetCollapse stateSort (op nerveTest) x).trans
    (LocallyConstant.ext fun _ => rfl)

/-- Neither of the original horizontal maps is injective on its variable-state sections. -/
theorem bothSections_noninjective :
    (¬ Function.Injective (horizontalSection chosen wholeHom stateSort (op nerveTest))) ∧
      (¬ Function.Injective (horizontalSection chosen secondTotal stateSort (op nerveTest))) := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  have distinct : Copying.nativeState base nerveTest false ≠ Copying.nativeState base nerveTest true := by
    intro same
    exact Bool.false_ne_true
      (congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) same)
  exact ⟨fun h => distinct (h ((firstSection _).trans (firstSection _).symm)),
    fun h => distinct (h ((secondSection _).trans (secondSection _).symm))⟩

/-- Both actual horizontal edges of the fixed nerve are noninvertible. -/
theorem bothEdges_notIso : (¬ IsIso firstEdge) ∧ (¬ IsIso secondEdge) := by
  constructor
  · intro iso
    letI : IsIso firstEdge := iso
    apply horizontal_notIso_of_section_noninjective chosen wholeHom stateSort (op nerveTest)
      bothSections_noninjective.1
    change IsIso ((FixedTotal.forget chosen names valueData).map firstEdge)
    infer_instance
  · intro iso
    letI : IsIso secondEdge := iso
    apply horizontal_notIso_of_section_noninjective chosen secondTotal stateSort (op nerveTest)
      bothSections_noninjective.2
    change IsIso ((FixedTotal.forget chosen names valueData).map secondEdge)
    infer_instance

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
