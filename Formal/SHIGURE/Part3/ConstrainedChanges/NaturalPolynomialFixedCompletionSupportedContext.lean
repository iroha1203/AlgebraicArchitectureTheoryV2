import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Supported context restriction of the original natural polynomial completions -/

universe u d hd x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges DeclarationContext PolynomialRealizations

variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (i : I) {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : CommRingCat.{u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ NaturalModels R (Selected.theory (V.val i)))
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ NaturalPolynomialFixedCompletion R ((ContextFamilies.chosenTheory D V).obj i) ι fixed)

local notation "restrictContext" => (ContextFamilies.contextRestrictionFunctor (R := R) (inside i))
local notation "sourceEvaluation" =>
  (Equivalence.functor (naturalPolynomialFixedCompletionEquivalence R
    (Functor.obj (ContextFamilies.chosenTheory D V) i) ι fixed))
local notation "targetEquivalence" =>
  (naturalPolynomialFixedCompletionEquivalence R (Functor.obj (ContextFamilies.chosenTheory D U) i)
    ι (fixed ⋙ restrictContext))
local notation "restrictedRecords" =>
  (givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) restrictContext)

/-- Restrict the same original natural polynomial packets, including all ranks and original H. -/
def naturalPolynomialFixedGivenContextPrimitiveRecords :
    C ⥤ NaturalPolynomialFixedCompletion R ((ContextFamilies.chosenTheory D U).obj i) ι
      (fixed ⋙ restrictContext) :=
  restrictedRecords ⋙ Equivalence.inverse targetEquivalence

/-- Evaluation of the target primitive packet recovers the whole supported natural-model reduct. -/
def naturalPolynomialFixedGivenContextPrimitiveRecordsEvaluationIso :
    naturalPolynomialFixedGivenContextPrimitiveRecords D i inside R ι fixed records ⋙
        Equivalence.functor targetEquivalence ≅ restrictedRecords :=
  Functor.associator restrictedRecords (Equivalence.inverse targetEquivalence)
      (Equivalence.functor targetEquivalence) ≪≫
    Functor.isoWhiskerLeft restrictedRecords (Equivalence.counitIso targetEquivalence) ≪≫
    Functor.rightUnitor restrictedRecords

/-- The original natural polynomial coefficient endpoint also has a supported context selector transport. -/
def naturalPolynomialFixedGivenContextSelectorTransport
    (hinj : Function.Injective ι.obj)
    {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E) :=
  givenCompletionSelectorTransport ι fixed (records ⋙ sourceEvaluation)
    hinj evaluation selector restrictContext

end SHIGURE.ConstrainedChanges
end
