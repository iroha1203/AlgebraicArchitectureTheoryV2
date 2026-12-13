import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeExample

/-! # The original tensor observation evaluates the actual chain comparison -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The empty arity supplies the unique argument tuple for reading the retained constant in
Construction 7.5. -/
private def noInput (R : CommAlgCat.{0} ℤ) (A : Models theory R) :
    ∀ i : TensorPosition ([] : List SortName), A.obj.carrier i.1 :=
  fun i => nomatch i.2

/-- The original nullary primitive picks its value in the retained carrier. -/
noncomputable def originalRead (R : CommAlgCat.{0} ℤ) (A : Models theory R) : A.obj.carrier none :=
  A.obj.total () (noInput R A)

/-- Preservation of the nullary operation forces the comparison at the middle vertex of Theorem 7.7
to preserve its read. -/
private theorem originalRead_preserved (R : CommAlgCat.{0} ℤ) {A B : Models theory R}
    (h : A ⟶ B) :
    h.hom.onSort none (originalRead R A) = originalRead R B :=
  (h.hom.preservesTotal () (noInput R A)).trans
    (congrArg (fun ys => B.obj.total () ys) (funext fun i => nomatch i.2))

/-- Use the coefficient family of the chosen tensor theories to compare direct and successive
reductions in Setup 7.1. -/
private noncomputable abbrev fixtureFamily := mixedCoefficientFamily theories.{0}
/-- Select vertex one of the included degree-two chain to evaluate both coefficient routes on the
same model in Theorem 7.7. -/
private noncomputable abbrev middlePoint := originalWholeChain.of.obj (1 : Fin 3)

/-- Successive scalar extension at the original middle vertex. -/
noncomputable def middleSuccessive :=
  (fixtureFamily.coefficientChange modFour middlePoint.base ⋙
    fixtureFamily.coefficientChange modFourToTwo middlePoint.base).obj middlePoint.fiber

/-- Direct scalar extension at the same original middle vertex. -/
noncomputable def middleDirect :=
  (fixtureFamily.coefficientChange (modFour ≫ modFourToTwo) middlePoint.base).obj middlePoint.fiber

/-- The original native state of the middle component of the coefficient comparison. -/
noncomputable def middleComparison :
    type_of% ((fixtureFamily.coefficientComposition modFour modFourToTwo middlePoint.base).hom.app
      middlePoint.fiber) :=
  (fixtureFamily.coefficientComposition modFour modFourToTwo middlePoint.base).hom.app middlePoint.fiber

/-- The state comes from the displayed whole chain comparison through the original theory inclusion. -/
theorem chainComparison_middle :
    (chainComparison.hom.iso.app 1).hom =
      (Pseudofunctor.CoGrothendieck.ι (mixedSemantics theories modTwoScalars)
        (originalWholeChain.of.obj 1).base).map middleComparison :=
  (changeNerveMapIso_component wholeComposition 2 originalWholeChain 1).trans
    (wholeComposition_hom (originalWholeChain.of.obj 1))

/-- The actual coefficient comparison sends the twice-extended original
observation value to the directly extended value at the same chain vertex. -/
theorem chainComparison_middle_originalRead :
    middleComparison.hom.onSort none (originalRead modTwoScalars middleSuccessive) =
      originalRead modTwoScalars middleDirect :=
  originalRead_preserved modTwoScalars middleComparison

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
