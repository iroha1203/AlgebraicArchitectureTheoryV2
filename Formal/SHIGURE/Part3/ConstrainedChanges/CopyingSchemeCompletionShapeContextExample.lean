import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateWitness
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCopyingDiagramShapeContextMode

/-! # Interchanging the actual Copying context and the span display -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Use both unitors of the span functor to align the fully fixed shapes for the context and shape
comparison in Theorem 8.12, step 5. -/
private def mixedSpanSquare :
    retainedStateSpanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ retainedStateSpanShape :=
  Functor.rightUnitor retainedStateSpanShape ≪≫ (Functor.leftUnitor retainedStateSpanShape).symm

set_option cleanup.letToHave false in
/-- The same retained copied state and original selector give both composite strict
routes involving the actual proper context restriction and both span edges. -/
def actualCopyingSpanContextCell (S : Coefficients) :=
  copyingBasedOriginalDiagramConditionalShapeContextCell (𝟭 WalkingParallelPair)
    Function.injective_id (𝟭 WalkingSpan) retainedStateSpanShape retainedStateSpanShape mixedSpanSquare Function.injective_id
    choices restricted_le_retained anchor tests diagram
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    retainedFixedStateEvaluation restrictedFixedStateEvaluation
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun S => retainedStateEvaluationSquare S (fun _ => rfl) (fun _ => rfl))
    (fun _ => Iso.refl _) S

universe v hv v' hv' u hu u' hu'

/-- The family arguments fix the fibers for checking naturality of a given shape and context
isomorphism on an arrow in Theorem 8.12, step 5. -/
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
    type_of% (mixedDisplayGammaNaturality jointRetainedStateFamily.2 jointRetainedStateSpanFamily.2 anchor.base
      (actualCopyingSpanContextCell anchor.base) (x := stateStrictPositive)
      (y := stateStrictFlipped) stateStrictGamma) :=
  mixedDisplayGammaNaturality jointRetainedStateFamily.2 jointRetainedStateSpanFamily.2 anchor.base
    (actualCopyingSpanContextCell anchor.base) (x := stateStrictPositive)
    (y := stateStrictFlipped) stateStrictGamma

/-- Use the source family of the supplied comparison to change coefficients on an arrow before
testing interchange in Theorem 8.12, step 5. -/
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
  coeffMapOriginalGamma jointRetainedStateFamily.2 (anchor.arrow reductionTest)
    (x := stateStrictPositive) (y := stateStrictFlipped) stateStrictGamma

/-- The mixed shape/proper-context cell compares the two actual composites
on the very same original Γ after nonflat coefficient transport. -/
theorem actualCopyingSpanContextCell_nonflat_gamma :
    type_of% (mixedDisplayGammaNaturality jointRetainedStateFamily.2 jointRetainedStateSpanFamily.2 reductionTest
      (actualCopyingSpanContextCell reductionTest) actualCopyingNonflatSourceGamma) :=
  mixedDisplayGammaNaturality jointRetainedStateFamily.2 jointRetainedStateSpanFamily.2 reductionTest
    (actualCopyingSpanContextCell reductionTest) actualCopyingNonflatSourceGamma

/-- Transport a point along the given coefficient arrow in the comparison's source family before
either restriction in Theorem 8.12, step 5. -/
private def coeffMapOriginalPoint
    {V : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    {U : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu,u}}
    (_original : FamilyComparison V U) {S T : Coefficients} (f : S ⟶ T)
    (x : V.obj (.mk S)) : V.obj (.mk T) :=
  (V.map f.toLoc).toFunctor.obj x

/-- Read both images of one point under the functors of the specified interchange isomorphism for
the witness test in Theorem 8.12, step 5. -/
private def mixedDisplayObjects
    {V : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    {V' : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv',v'}}
    {U : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu,u}}
    {U' : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hu',u'}}
    (_original : FamilyComparison V U) (_restricted : FamilyComparison V' U')
    (S : Coefficients) {before after : V.obj (.mk S) ⥤ U'.obj (.mk S)}
    (_cell : before ≅ after) (x : V.obj (.mk S)) : (U'.obj (.mk S)) × (U'.obj (.mk S)) :=
  (before.obj x, after.obj x)

/-- Both mixed routes act on the same original true point after actual nonflat reduction. -/
def actualRetainedStateNonflatMixedObjects :=
  mixedDisplayObjects jointRetainedStateFamily.2 jointRetainedStateSpanFamily.2 reductionTest
    (actualCopyingSpanContextCell reductionTest)
    (coeffMapOriginalPoint jointRetainedStateFamily.2 (anchor.arrow reductionTest) stateStrictPositive)

/-- Both actual mixed routes retain the true witness in the proper shaped target. -/
theorem actualRetainedStateNonflatMixedObjects_witness :
    actualRetainedStateNonflatMixedObjects.1.snd = Discrete.mk true ∧
      actualRetainedStateNonflatMixedObjects.2.snd = Discrete.mk true :=
  ⟨stateSpanReduction_witness actualRetainedStateNonflatMixedObjects.1,
    stateSpanReduction_witness actualRetainedStateNonflatMixedObjects.2⟩

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
