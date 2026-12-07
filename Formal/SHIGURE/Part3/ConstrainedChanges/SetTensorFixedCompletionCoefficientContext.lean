import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionFixedCoefficientContext
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes
import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter

/-! # Native Set and tensor coefficient/context transport on fixed primitive packets -/

section

universe u d hd x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges DeclarationContext

variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I) (i : I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {k₀ : Type u} [CommRing k₀] {R S : CommAlgCat.{u} k₀} (f : R ⟶ S)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ Model (Selected.theory (V.val i)))
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ PrimitiveFixedCompletion (Selected.theory (V.val i)) ι fixed)

local notation "restrictContext" =>
  (CoefficientTheoryFamily.coefficientChange (SetTheory.ChosenInterpretations.contextCoefficientFamily D)
    (Quiver.Hom.op (homOfLE inside)) i)
private abbrev setCoefficientAction (T : Theory.{u}) {k₀ : Type u} [CommRing k₀]
    {R S : CommAlgCat.{u} k₀} (g : R ⟶ S) :=
  ((nativeSetDiagramMeaning k₀ T).map g.toLoc).toFunctor

local notation "coefficientU" => setCoefficientAction (Selected.theory (Subtype.val U i)) f
local notation "coefficientV" => setCoefficientAction (Selected.theory (Subtype.val V i)) f
local notation "originalReadout" =>
  (Equivalence.functor (primitiveFixedDiagramEvaluationEquivalence (Selected.theory (Subtype.val V i)) ι fixed))

/-- The two native Set routes compare by the unitors of the constant coefficient action. -/
def setFixedCoefficientContextChi :
    restrictContext ⋙ coefficientU ≅ coefficientV ⋙ restrictContext :=
  Functor.rightUnitor restrictContext ≪≫ (Functor.leftUnitor restrictContext).symm

/-- The same original fixed Set packets and their selected witnesses are restored on both routes. -/
def setFixedGivenCoefficientContextSelectorRestoration
    (hinj : Function.Injective ι.obj)
    {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E) :=
  givenCompletionFixedCoefficientContextRestoration ι fixed (records ⋙ originalReadout)
    restrictContext coefficientU coefficientV restrictContext
    (setFixedCoefficientContextChi D i inside f) hinj evaluation selector

end SHIGURE.ConstrainedChanges
end

end

section

universe u d hd x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open SHIGURE.SemanticChanges.TensorTheory

variable {I : Type d} [Category.{hd} I] {k₀ : Type u} [CommRing k₀]
  {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k₀ I}
  (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications.{u,d,hd,x} D) (i : I)
  {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
  {R S : CommAlgCat.{u} k₀} (f : R ⟶ S)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ SHIGURE.SemanticChanges.TensorTheory.Models (SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val V i)) (R : Type u))
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ TensorFixedNativeCompletion k₀ R (V.val i).selected ι fixed)

local notation "restrictR" =>
  (CoefficientTheoryFamily.coefficientChange
    (SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A R) (Quiver.Hom.op (homOfLE inside)) i)
local notation "restrictS" =>
  (CoefficientTheoryFamily.coefficientChange
    (SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily A S) (Quiver.Hom.op (homOfLE inside)) i)
local notation "coefficientU" => (SHIGURE.SemanticChanges.TensorTheory.coefficientChange (SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val U i)) f)
local notation "coefficientV" => (SHIGURE.SemanticChanges.TensorTheory.coefficientChange (SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val V i)) f)
local notation "originalReadout" =>
  (Equivalence.functor (nativePrimitiveFixedCompletionEquivalence _
    (tensorFixedNativeHomEquiv k₀ R (SHIGURE.SemanticChanges.TensorTheory.Context.selected (Subtype.val V i))) ι fixed))

/-- The original tensor context square gives the comparison at the fixed theory on all native linear maps. -/
def tensorFixedCoefficientContextChi :
    restrictR ⋙ coefficientU ≅ coefficientV ⋙ restrictS :=
  eqToIso (SHIGURE.SemanticChanges.TensorTheory.Context.coefficientSquare (inside i) f)

/-- Restore the same original tensor primitive packets and selected witnesses along both native routes. -/
def tensorFixedGivenCoefficientContextSelectorRestoration
    (hinj : Function.Injective ι.obj)
    {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E) :=
  givenCompletionFixedCoefficientContextRestoration ι fixed (records ⋙ originalReadout)
    restrictR coefficientU coefficientV restrictS
    (tensorFixedCoefficientContextChi A i inside f) hinj evaluation selector

end SHIGURE.ConstrainedChanges
end

end
