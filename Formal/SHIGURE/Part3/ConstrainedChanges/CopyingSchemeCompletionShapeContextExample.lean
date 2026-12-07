import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionShapeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionStrictPoint
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCopyingDiagramShapeContextMode

/-! # Interchanging the actual Copying context and the span display -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private def mixedSpanSquare :
    spanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ spanShape :=
  Functor.rightUnitor spanShape ≪≫ (Functor.leftUnitor spanShape).symm

set_option cleanup.letToHave false in
/-- The same original copied relation and selector give both composite strict
routes involving the actual proper context restriction and both span edges. -/
def actualCopyingSpanContextCell (S : Coefficients) :=
  copyingBasedOriginalDiagramConditionalShapeContextCell (𝟭 WalkingParallelPair)
    Function.injective_id (𝟭 WalkingSpan) spanShape spanShape mixedSpanSquare Function.injective_id
    choices restricted_le_retained anchor tests diagram
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    (evaluatedConstant relationValue) (evaluatedConstant relationValue)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intros
      change (_ : Discrete.mk relationValue ⟶ Discrete.mk relationValue) = _
      exact Subsingleton.elim _ _))
    (fun _ => Iso.refl _) S

universe v hv v' hv' u hu u' hu'

private theorem mixedDisplayGammaNaturality
    {V : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    {V' : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv',v'}}
    {U : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu,u}}
    {U' : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu',u'}}
    (_original : FamilyComparison V U) (_restricted : FamilyComparison V' U')
    (S : Coefficients) {before after : V.obj (.mk S) ⥤ U'.obj (.mk S)}
    (comparison : before ≅ after) {x y : V.obj (.mk S)} (gamma : x ⟶ y) :
    before.map gamma ≫ comparison.hom.app y = comparison.hom.app x ≫ after.map gamma :=
  comparison.hom.naturality gamma

/-- The same original actual Γ is natural across these two strict routes. -/
theorem actualCopyingSpanContextCell_gamma :
    type_of% (mixedDisplayGammaNaturality jointStrictFamily.2 jointSpanFamily.2 anchor.base
      (actualCopyingSpanContextCell anchor.base) (x := actualStrictSourcePositive)
      (y := actualStrictSourceFlipped) actualStrictSourceGamma) :=
  mixedDisplayGammaNaturality jointStrictFamily.2 jointSpanFamily.2 anchor.base
    (actualCopyingSpanContextCell anchor.base) (x := actualStrictSourcePositive)
    (y := actualStrictSourceFlipped) actualStrictSourceGamma

private def coeffMapOriginalGamma
    {V : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    {U : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu,u}}
    (_original : FamilyComparison V U) {S T : Coefficients} (f : S ⟶ T)
    {x y : V.obj (.mk S)} (gamma : x ⟶ y) :
    (V.map f.toLoc).toFunctor.obj x ⟶ (V.map f.toLoc).toFunctor.obj y :=
  (V.map f.toLoc).toFunctor.map gamma

/-- The original strict Γ is read after the actual nonflat reduction of the
same original coefficient family. -/
def actualCopyingNonflatSourceGamma :=
  coeffMapOriginalGamma jointStrictFamily.2 (anchor.arrow reductionTest)
    (x := actualStrictSourcePositive) (y := actualStrictSourceFlipped) actualStrictSourceGamma

/-- The mixed shape/proper-context cell compares the two actual composites
on the very same original Γ after nonflat coefficient transport. -/
theorem actualCopyingSpanContextCell_nonflat_gamma :
    type_of% (mixedDisplayGammaNaturality jointStrictFamily.2 jointSpanFamily.2 reductionTest
      (actualCopyingSpanContextCell reductionTest) actualCopyingNonflatSourceGamma) :=
  mixedDisplayGammaNaturality jointStrictFamily.2 jointSpanFamily.2 reductionTest
    (actualCopyingSpanContextCell reductionTest) actualCopyingNonflatSourceGamma

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
