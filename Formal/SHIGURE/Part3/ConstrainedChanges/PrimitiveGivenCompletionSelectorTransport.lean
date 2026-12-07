import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNaturality

/-! # Native coefficient and context transport on admitted primitive completions -/

universe j hj k hk a ha b hb c hc e he w hw s hs t ht
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Total
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {S : Type s} [Category.{hs} S] {T : Type t} [Category.{ht} T]
  (F : TheorySemantics.{s,hs,w,hw} S) (G : TheorySemantics.{t,ht,w,hw} T)
  {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)
  (raw : C ⥤ PrimitiveTotalCompletion F ι fixed)
  (H : TotalCategory F ⥤ TotalCategory G)

local notation "primitiveRecords" =>
  Equivalence.functor (primitiveTotalDiagramEvaluationEquivalence F ι fixed)
local notation "targetPrimitiveRecords" =>
  Equivalence.functor (primitiveTotalDiagramEvaluationEquivalence G ι (fixed ⋙ H))

/-- The actual target completion reader agrees on the original admitted
record with transport followed by the constructed native primitive readback. -/
def primitiveGivenCompletionTransportEvaluationIso :
    (raw ⋙ primitiveTotalPostcompose F G ι fixed H) ⋙ targetPrimitiveRecords ≅
      givenCompletionTransportedRecords ι fixed (raw ⋙ primitiveRecords) H :=
  CategoryTheory.Functor.associator raw (primitiveTotalPostcompose F G ι fixed H)
    targetPrimitiveRecords ≪≫
      CategoryTheory.Functor.isoWhiskerLeft raw
        (primitiveTotalTransportEvaluationIso F G ι fixed ι (fixed ⋙ H)
          (diagramCompletionPostcompose ι fixed H)) ≪≫
      (CategoryTheory.Functor.associator raw primitiveRecords
        (diagramCompletionPostcompose ι fixed H)).symm

end Total

section Coefficients
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I) {R S : A} (f : R ⟶ S)
  {C : Type c} [Groupoid.{hc} C] (ι : K ⥤ J)
  (fixed : K ⥤ TotalCategory (family.obj (.mk R)))
  (raw : C ⥤ PrimitiveTotalCompletion (family.obj (.mk R)) ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type e} [Category.{he} E] {W : Type t} [Category.{ht} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Each original admitted coefficient completion is transported by the
actual coefficient map before the strict display is rebuilt. -/
def primitiveGivenCoefficientSelectorTransport :=
  givenCompletionSelectorTransport ι fixed
    (raw ⋙ (primitiveTotalDiagramEvaluationEquivalence (family.obj (.mk R)) ι fixed).functor)
    hinj evaluation selector (Pseudofunctor.CoGrothendieck.map (family.map f.toLoc))

end Coefficients

section Contexts
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {I : Type b} [Category.{hb} I] (D : SetTheory.ChosenInterpretations.{a} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) {C : Type c} [Groupoid.{hc} C] (ι : K ⥤ J)
  (fixed : K ⥤ TotalCategory (D.models V).toPseudoFunctor')
  (raw : C ⥤ PrimitiveTotalCompletion (D.models V).toPseudoFunctor' ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type e} [Category.{he} E] {W : Type t} [Category.{ht} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Each original admitted Set completion is transported by the supported
native context restriction before the strict display is rebuilt. -/
def primitiveGivenContextSelectorTransport :=
  givenCompletionSelectorTransport ι fixed
    (raw ⋙
      (primitiveTotalDiagramEvaluationEquivalence (D.models V).toPseudoFunctor' ι fixed).functor)
    hinj evaluation selector (D.contextModelRestriction inside)

end Contexts
end SHIGURE.ConstrainedChanges
end
