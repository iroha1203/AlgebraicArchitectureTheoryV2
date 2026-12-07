import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedShapeStrictFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalConditionalEvaluatedShapeContext

/-! # The mixed native context and shape comparison on the original evaluated strict displays -/

universe r hr j hj k hk j' hj' k' hk' a ha b hb w hw q hq
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section TestedOriginalConditionalConsumer
attribute [local instance] NativeDecoratedTransport.originalJointAdmittedGroupoid
variable {B : Type r} [Category.{hr} B]
  (anchor : CompletionCoefficientAnchor B)
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J)
  (fixed : Kfix ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
    (.mk anchor.base)) (hinj : Function.Injective ι.obj)
  {J' : Type j'} [Category.{hj'} J'] {Kfix' : Type k'} [Category.{hk'} Kfix']
  (ι' : Kfix' ⥤ J') (L : J' ⥤ J) (l : Kfix' ⥤ Kfix) (square : l ⋙ ι ≅ ι' ⋙ L)
  (hinj' : Function.Injective ι'.obj)
  (DV : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyV tests J))
  (DU : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyU tests J))
  (parameters : ∀ S, DV.decoration S ⟶
    ((originalTestedPrimitiveContext familyV familyU tests J native).app S).op.toPseudoFunctor.comp
      (DU.decoration S))
  (witness : OriginalContextWitness
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters (@witness))
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)

/-- Paste restriction with the native context comparison in either order,
on the same actual coefficient graph of admitted records, evaluations and selectors.
The restricted fixed inclusion is injective on objects. The caller supplies the original
evaluation and selector squares. The endpoint comparison comes from the existing native family.
-/
def nativeBasedOriginalDiagramConditionalShapeContextCell :=
  fun unitFiber compositionFiber
      (extraV : ∀ S, Records (DV.decoration S) → Prop)
      (extraU : ∀ S, Records (DU.decoration S) → Prop)
      (keepV : ∀ {S T : B} (f : S ⟶ T) x, extraV S x →
        extraV T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor
          (DV.decoration S) (DV.decoration T) (DV.map f)).obj x))
      (keepU : ∀ {S T : B} (f : S ⟶ T) x, extraU S x →
        extraU T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyU tests J).map f.toLoc).toFunctor
          (DU.decoration S) (DU.decoration T) (DU.map f)).obj x))
      (keepContext : ∀ S x, extraV S x → extraU S
        ((recordMap ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
          (DV.decoration S) (DU.decoration S) (parameters S)).obj x)) =>
  letI _nativeAdmittedV (S : B) :
      Groupoid ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) :=
    @Groupoid.ofIsGroupoid
      ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S))
      (Cat.str ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)))
      (inferInstanceAs (IsGroupoid
        ((show ObjectProperty (Records (DV.decoration S)) from extraV S).FullSubcategory)))
  letI _nativeAdmittedU (S : B) :
      Groupoid ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S)) :=
    @Groupoid.ofIsGroupoid
      ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S))
      (Cat.str ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S)))
      (inferInstanceAs (IsGroupoid
        ((show ObjectProperty (Records (DU.decoration S)) from extraU S).FullSubcategory)))
  fun EV EU WV WU evaluationV evaluationU values valuesNatural witnesses witnessesNatural
      selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare S =>
  let totalV := tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)
  let totalU := tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)
  let admittedV := admittedFamily DV coherentV extraV (@keepV)
  let admittedU := admittedFamily DU coherentU extraU (@keepU)
  let readoutV := originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)
  let readoutU := originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)
  let fixedV (A : B) := fixed ⋙ (totalV.map (anchor.arrow A).toLoc).toFunctor
  let fixedU (A : B) :=
    (fixed ⋙ native.app anchor.base) ⋙ (totalU.map (anchor.arrow A).toLoc).toFunctor
  let recordsV (A : B) : (admittedV.obj (.mk A) : Type _) ⥤
      Core (J ⥤ (totalV.obj (.mk A) : Type _)) := readoutV.app A
  let recordsU (A : B) : (admittedU.obj (.mk A) : Type _) ⥤
      Core (J ⥤ (totalU.obj (.mk A) : Type _)) := readoutU.app A
  originalConditionalEvaluatedShapeContextCell
    (PV := basedDiagramRecordEndpointFamily anchor
      (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
      (admittedFamily DV coherentV extraV (@keepV))
      (originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)) ι fixed)
    (PU := basedDiagramRecordEndpointFamily anchor
      (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU))
      (admittedFamily DU coherentU extraU (@keepU))
      (originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU))
      ι (fixed ⋙ native.app anchor.base))
    (originalTestedAdmittedShapeEndpointComparison
      (anchor := anchor)
      (familyV := familyV) (familyU := familyU) (tests := tests) (J := J) (native := native)
      (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness)
      (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)
      (extraV := extraV) (extraU := extraU) (keepV := @keepV) (keepU := @keepU)
      (keepContext := keepContext)
      (joint := originalAdmittedJointComparison
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext)
      (appLaw := fun S => originalAdmittedJointComparison_app
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext S)
      (gammaLaw := fun {_S _T} f x => heq_of_eq (originalAdmittedJointComparison_comparison
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext f x))
      (readoutLaw := fun S => originalAdmittedJointComparison_readout
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext S)
      ι fixed)
    EV EU WV WU evaluationV evaluationU values valuesNatural witnesses witnessesNatural
    selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
    (fun A => Cat.of (OriginalDiagramGivenStrictDisplay ι (fixedV A) (recordsV A)))
    (fun A => Cat.of (OriginalDiagramGivenStrictDisplay ι (fixedU A) (recordsU A)))
    (fun A => originalDiagramGivenStrictification ι (fixedV A) (recordsV A) hinj)
    (fun A => originalDiagramGivenStrictification ι (fixedU A) (recordsU A) hinj)
    (fun S => originalBasedShapeStrictDisplay anchor totalV ι fixed admittedV readoutV ι' L l square S)
    (fun S => originalBasedShapeStrictDisplay anchor totalU ι (fixed ⋙ native.app anchor.base)
      admittedU readoutU ι' L l square S)
    (fun S => originalBasedShapeGivenStrictification
      anchor totalV ι fixed admittedV readoutV ι' L l square hinj' S)
    (fun S => originalBasedShapeGivenStrictification
      anchor totalU ι (fixed ⋙ native.app anchor.base) admittedU readoutU ι' L l square hinj' S) S

end TestedOriginalConditionalConsumer
end SHIGURE.ConstrainedChanges
end
