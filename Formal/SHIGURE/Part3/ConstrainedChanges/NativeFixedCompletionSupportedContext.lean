import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter

/-! # Supported declarations in the original fixed completion -/

universe d hd u x j hj k hk c hc ev hev w hw a ha b hb p hp
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges Opposite DeclarationContext
open AlgebraicGeometry PolynomialRealizations

/-- Apply the target equivalence counit after transporting completions along the given functor to
recover their evaluation in Theorem 8.12. -/
private def fixedContextReadbackEvaluationIso
    {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
    {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
    {C : Type c} [Groupoid.{hc} C] {P : Type p} [Groupoid.{hp} P]
    (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)
    (H : A ⥤ B) (target : P ≌ DiagramCompletion ι (fixed ⋙ H)) :
    (givenCompletionTransportedRecords ι fixed records H ⋙ target.inverse) ⋙ target.functor ≅
      givenCompletionTransportedRecords ι fixed records H :=
  CategoryTheory.Functor.associator (givenCompletionTransportedRecords ι fixed records H)
      target.inverse target.functor ≪≫
    CategoryTheory.Functor.isoWhiskerLeft
      (givenCompletionTransportedRecords ι fixed records H) target.counitIso ≪≫
    CategoryTheory.Functor.rightUnitor (givenCompletionTransportedRecords ι fixed records H)

section Set
variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I) (i : I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ Model (Selected.theory (V.val i)))
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ PrimitiveFixedCompletion (Selected.theory (V.val i)) ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

local notation "contextReduct" =>
  (CoefficientTheoryFamily.coefficientChange
    (SetTheory.ChosenInterpretations.contextCoefficientFamily D) (Quiver.Hom.op (homOfLE inside)) i)
local notation "sourceEvaluation" =>
  (Equivalence.functor (primitiveFixedDiagramEvaluationEquivalence (Selected.theory (Subtype.val V i)) ι fixed))
local notation "targetEquivalence" =>
  (primitiveFixedDiagramEvaluationEquivalence (Selected.theory (Subtype.val U i)) ι (fixed ⋙ contextReduct))

/-- Read the restricted Set records into the original primitive packets of the selected target theory. -/
def setFixedGivenContextPrimitiveRecords :
    C ⥤ PrimitiveFixedCompletion (Selected.theory (U.val i)) ι (fixed ⋙ contextReduct) :=
  givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct ⋙
    Equivalence.inverse targetEquivalence

/-- Evaluation of the restricted primitive packet recovers the actual Set context reduct. -/
def setFixedGivenContextPrimitiveRecordsEvaluationIso :
    setFixedGivenContextPrimitiveRecords D i inside ι fixed records ⋙ Equivalence.functor targetEquivalence ≅
      givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct :=
  fixedContextReadbackEvaluationIso ι fixed (records ⋙ sourceEvaluation) contextReduct targetEquivalence

/-- At a fixed chosen Set theory the genuine inclusion of closed contexts
acts on the original primitive completion and arbitrary selector. -/
def setFixedGivenContextSelectorTransport :=
  givenCompletionSelectorTransport ι fixed (records ⋙ sourceEvaluation)
    hinj evaluation selector contextReduct

end Set

section Copying
variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I) (i : I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ CopyingTheory.Models (Selected.theory (V.val i)) R.unop)
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ CopyingFixedNativeCompletion R.unop (Selected.theory (V.val i)) ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

local notation "contextReduct" =>
  (CoefficientTheoryFamily.coefficientChange
    (SetTheory.ChosenInterpretations.copyingContextFamilyAt D R) (Quiver.Hom.op (homOfLE inside)) i)
local notation "sourceEvaluation" =>
  (Equivalence.functor (nativePrimitiveFixedCompletionEquivalence _
    (copyingFixedNativeHomEquiv (Opposite.unop R) (Selected.theory (Subtype.val V i))) ι fixed))
local notation "targetEquivalence" =>
  (nativePrimitiveFixedCompletionEquivalence _
    (copyingFixedNativeHomEquiv (Opposite.unop R) (Selected.theory (Subtype.val U i))) ι (fixed ⋙ contextReduct))

/-- Read the restricted copying records into original primitive sheaf maps on the same scheme. -/
def copyingFixedGivenContextPrimitiveRecords :
    C ⥤ CopyingFixedNativeCompletion R.unop (Selected.theory (U.val i)) ι (fixed ⋙ contextReduct) :=
  givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct ⋙
    Equivalence.inverse targetEquivalence

/-- Evaluation of the restricted primitive packet recovers the actual copying context reduct. -/
def copyingFixedGivenContextPrimitiveRecordsEvaluationIso :
    copyingFixedGivenContextPrimitiveRecords D i inside R ι fixed records ⋙ Equivalence.functor targetEquivalence ≅
      givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct :=
  fixedContextReadbackEvaluationIso ι fixed (records ⋙ sourceEvaluation) contextReduct targetEquivalence

/-- At a fixed copying theory the actual supported native sheaf reduct
acts on the original primitive completion and arbitrary selector over any scheme. -/
def copyingFixedGivenContextSelectorTransport :=
  givenCompletionSelectorTransport ι fixed (records ⋙ sourceEvaluation)
    hinj evaluation selector contextReduct

end Copying

section Tensor
variable {I : Type d} [Category.{hd} I] {k₀ : Type u} [CommRing k₀]
  {D : _root_.SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k₀ I}
  (A : _root_.SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications.{u,d,hd,x} D) (i : I)
  {U V : _root_.SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A} (inside : U ≤ V) (R : CommAlgCat.{u} k₀)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ SHIGURE.SemanticChanges.TensorTheory.Models (V.val i).selected R)
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ TensorFixedNativeCompletion k₀ R (V.val i).selected ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

local notation "contextReduct" =>
  (CoefficientTheoryFamily.coefficientChange
    (_root_.SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A R) (Quiver.Hom.op (homOfLE inside)) i)
local notation "sourceEvaluation" =>
  (Equivalence.functor (nativePrimitiveFixedCompletionEquivalence _
    (tensorFixedNativeHomEquiv k₀ R (_root_.SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val V i))) ι fixed))
local notation "targetEquivalence" =>
  (nativePrimitiveFixedCompletionEquivalence _
    (tensorFixedNativeHomEquiv k₀ R (_root_.SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val U i))) ι (fixed ⋙ contextReduct))

/-- Read the restricted tensor records into original linear primitive maps of the selected target theory. -/
def tensorFixedGivenContextPrimitiveRecords :
    C ⥤ TensorFixedNativeCompletion k₀ R (U.val i).selected ι (fixed ⋙ contextReduct) :=
  givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct ⋙
    Equivalence.inverse targetEquivalence

/-- Evaluation of the restricted primitive packet recovers the actual tensor context reduct. -/
def tensorFixedGivenContextPrimitiveRecordsEvaluationIso :
    tensorFixedGivenContextPrimitiveRecords A i inside R ι fixed records ⋙ Equivalence.functor targetEquivalence ≅
      givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct :=
  fixedContextReadbackEvaluationIso ι fixed (records ⋙ sourceEvaluation) contextReduct targetEquivalence

/-- At a fixed tensor theory the checked declaration reduct acts on the
original native primitive arrows and fixed identification. -/
def tensorFixedGivenContextSelectorTransport :=
  givenCompletionSelectorTransport ι fixed (records ⋙ sourceEvaluation)
    hinj evaluation selector contextReduct

end Tensor

section Polynomial
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (i : I) {U V : D.ClosedContextFamily} (inside : U ≤ V) (X : Scheme.{u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ LocallyFreePolynomialModels X ((ContextFamilies.chosenTheory D V).obj i).obj)
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ SheafPolynomialFixedCompletion X ((ContextFamilies.chosenTheory D V).obj i) ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

local notation "contextReduct" =>
  (CoefficientTheoryFamily.coefficientChange
    (SheafContextFamilies.chosenContextFamily D X) (Quiver.Hom.op (homOfLE inside)) i)
local notation "sourceEvaluation" =>
  (Equivalence.functor (sheafPolynomialFixedCompletionEquivalence X
    (Functor.obj (ContextFamilies.chosenTheory D V) i) ι fixed))
local notation "targetEquivalence" =>
  (sheafPolynomialFixedCompletionEquivalence X (Functor.obj (ContextFamilies.chosenTheory D U) i)
    ι (fixed ⋙ contextReduct))

/-- Read the restricted polynomial records into original locally free primitive sheaf maps. -/
def polynomialFixedGivenContextPrimitiveRecords :
    C ⥤ SheafPolynomialFixedCompletion X ((ContextFamilies.chosenTheory D U).obj i) ι
      (fixed ⋙ contextReduct) :=
  givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct ⋙
    Equivalence.inverse targetEquivalence

/-- Evaluation of the restricted primitive packet recovers the actual polynomial sheaf context reduct. -/
def polynomialFixedGivenContextPrimitiveRecordsEvaluationIso :
    polynomialFixedGivenContextPrimitiveRecords D i inside X ι fixed records ⋙ Equivalence.functor targetEquivalence ≅
      givenCompletionTransportedRecords ι fixed (records ⋙ sourceEvaluation) contextReduct :=
  fixedContextReadbackEvaluationIso ι fixed (records ⋙ sourceEvaluation) contextReduct targetEquivalence

/-- The native fixed polynomial sheaf reduct transports the same original
completion and selector over the whole original scheme. -/
def polynomialFixedGivenContextSelectorTransport :=
  givenCompletionSelectorTransport ι fixed (records ⋙ sourceEvaluation)
    hinj evaluation selector contextReduct

end Polynomial
end SHIGURE.ConstrainedChanges
end
