import Formal.SHIGURE.Part2.StackQuantities.PrimitiveStructureExamples
import Formal.SHIGURE.Part2.StackQuantities.OriginalLawPredicateExamples
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCoherence

/-! # Actual quantity-problem and common-atlas predicate tests

The integer-label problem has the nonzero quantity module and genuine Law
`q(1)=1`. Its valid common atlas is compared with an empty allowed-label
chart on the same nonempty arithmetic base.

## Implementation notes

A second problem keeps the quantity and Law syntax but replaces the original
singleton input sheaf by a two-label sheaf mapping to the empty input tuple.
The resulting map is not mono; the failure is proved on actual sections.
-/

noncomputable section
namespace SHIGURE.StackQuantities.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent

/-- The concrete Law problem retains every original integer quantity label. -/
abbrev integerLawProblem := fixedSetQuantityProblem integerAlgebraPresentation

/-- All original input and operation requirements hold for the genuine integer Law. -/
theorem integerLawProblem_valid : integerLawProblem.Valid :=
  fixedSetQuantityProblem_valid integerAlgebraPresentation

/-- Its singleton allowed-input sheaf is the original empty-tuple subsheaf. -/
theorem integerLawProblem_compatibleInputs : integerLawProblem.HasCompatibleLawInputs :=
  integerLawProblem_valid.2.2.2.2.2

/-- The actual represented identity atlas simultaneously splits all integer labels and Laws. -/
theorem integerLawAtlas_valid :
    (fixedSetSplittingAtlas integerAlgebraPresentation).IsValid :=
  fixedSetSplittingAtlas_valid integerAlgebraPresentation

/-- The full allowed-label chart is exactly the original singleton input sheaf. -/
theorem integerLawChart_preservesInputs :
    (fixedSetCommonLawChart integerAlgebraPresentation integerAlgebraTest
      integerAlgebraChart).PreservesInputs :=
  fixedSetCommonLawChart_inputs integerAlgebraPresentation _ _

/-- A malformed input datum retains a nonempty Boolean sheaf and its actual transitions. -/
def duplicatedLawInputs : StackQuantityProblem (fixedSetPrimitiveStructure integerAlgebraPresentation) :=
  { integerLawProblem with
    allowedInputSheaf T _ := booleanSheaf T.base
    allowedInputMap _ _ := Limits.Pi.lift (fun i => Fin.elim0 i)
    allowedInputTransition f _ := (booleanPullbackIso f.base).hom }

/-- Collapsing two distinct actual sections to the empty tuple is not an input subsheaf. -/
theorem duplicatedLawInputs_not_compatible : ¬ duplicatedLawInputs.HasCompatibleLawInputs := by
  intro h
  let l : duplicatedLawInputs.laws.Law := ⟨PUnit.unit, PUnit.unit⟩
  let m := duplicatedLawInputs.allowedInputMap integerAlgebraTest l
  haveI : Mono m := h.1 integerAlgebraTest l
  let a := booleanSheafMap integerAlgebraTest.base (fun _ => false)
  let b := booleanSheafMap integerAlgebraTest.base (fun _ => true)
  have eq : a ≫ m = b ≫ m := by
    apply Limits.Pi.hom_ext
    intro i
    exact Fin.elim0 i
  have eq' := (cancel_mono m).mp eq
  have value := congrArg (fun g => g.val.app (op (Over.mk (𝟙 integerAlgebraTest.base)))
    (LocallyConstant.const integerAlgebraTest.base false)) eq'
  have e := congrArg (fun s : LocallyConstant integerAlgebraTest.base Bool =>
    s (show Spec (CommRingCat.of ℤ) from ⟨⊥, Ideal.isPrime_bot⟩)) value
  exact Bool.false_ne_true e

/-- The actual invalid input datum fails the conjunction defining original validity. -/
theorem duplicatedLawInputs_not_valid : ¬ duplicatedLawInputs.Valid := by
  intro h
  exact duplicatedLawInputs_not_compatible h.2.2.2.2.2

/-- An empty declared subset on the same original quantity and Law syntax. -/
def emptyIntegerLawChart
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of ℤ))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure integerAlgebraPresentation) T) :
    CommonLawSplittingChart integerLawProblem T c where
  allowedLabels _ := ∅

/-- The empty label chart cannot represent a nonempty original input sheaf. -/
theorem emptyIntegerLawChart_not_preservesInputs
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of ℤ))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure integerAlgebraPresentation) T)
    (x : T.base) : ¬ (emptyIntegerLawChart T c).PreservesInputs := by
  intro h
  obtain ⟨e, _⟩ := h ⟨PUnit.unit, PUnit.unit⟩
  let s : LocallyConstant T.base
      {v // v ∈ (emptyIntegerLawChart T c).allowedLabels ⟨PUnit.unit, PUnit.unit⟩} :=
    e.hom.val.app (op (Over.mk (𝟙 T.base))) (LocallyConstant.const T.base PUnit.unit)
  exact (s x).property

/-- The identity integer test supplies the actual nonempty counterexample chart. -/
theorem emptyIntegerIdentityLawChart_not_preservesInputs :
    ¬ (emptyIntegerLawChart integerAlgebraTest integerAlgebraChart).PreservesInputs :=
  emptyIntegerLawChart_not_preservesInputs _ _
    (show Spec (CommRingCat.of ℤ) from ⟨⊥, Ideal.isPrime_bot⟩)

/-- The original valid atlas with its label relation independently replaced by the empty relation. -/
def emptyIntegerLawAtlas : CommonSplittingAtlas integerLawProblem :=
  { fixedSetSplittingAtlas integerAlgebraPresentation with
    lawSplitting _i := emptyIntegerLawChart _ _ }

/-- The same nonempty atlas fails validity because its actual allowed-label splitting is wrong. -/
theorem emptyIntegerLawAtlas_not_valid : ¬ emptyIntegerLawAtlas.IsValid := by
  intro h
  exact emptyIntegerLawChart_not_preservesInputs _ _
    (show Spec (CommRingCat.of ℤ) from ⟨⊥, Ideal.isPrime_bot⟩)
      (h.2.2.2.2 PUnit.unit)

/-- The main construction applied to the actual nonzero integer-label Law problem. -/
def integerLawQuantitySheaf := integerLawProblem.quantitySheaf integerLawProblem_valid
  (fixedSetSplittingAtlas integerAlgebraPresentation) integerLawAtlas_valid

/-- The constructed quantity sheaf retains the nonzero original integer quantities. -/
theorem integerLawQuantitySheaf_id_ne_zero :
    𝟙 (integerLawQuantitySheaf.module integerAlgebraTest) ≠ 0 :=
  integerQuantityCoproduct_id_ne_zero

/-- The actual Definition 6.9 inputs produce a quasi-coherent Cartesian coherent quantity sheaf. -/
theorem integerLawQuantitySheaf_valid : integerLawQuantitySheaf.IsQuasiCoherent ∧
    integerLawQuantitySheaf.IsCartesian ∧ integerLawQuantitySheaf.IsCoherent :=
  ⟨integerLawProblem.quantitySheaf_quasiCoherent integerLawProblem_valid
      (fixedSetSplittingAtlas integerAlgebraPresentation) integerLawAtlas_valid,
    integerLawProblem.quantitySheaf_isCartesian integerLawProblem_valid
      (fixedSetSplittingAtlas integerAlgebraPresentation) integerLawAtlas_valid,
    integerLawProblem.quantitySheaf_isCoherent integerLawProblem_valid
      (fixedSetSplittingAtlas integerAlgebraPresentation) integerLawAtlas_valid⟩

end SHIGURE.StackQuantities.Examples
