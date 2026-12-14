import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionFixedCoefficientContext
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes
import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramCompletion

/-! # Native Set, Tensor and Copying coefficient and context comparisons on fixed completions -/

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
/-- Use the constant Set action along an algebra map to compare coefficient change and context
restriction by unitors in Theorem 8.12. -/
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

section

universe u i hi x j hj k hk c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory DeclarationContext Opposite SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {I : Type i} [Category.{hi} I]
  (D : SetTheory.ChosenInterpretations.{u,i,hi,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {R S : Scheme.{u}ᵒᵖ} (f : R ⟶ S) (theoryIndex : I)

local notation "contextR" =>
  (CoefficientTheoryFamily.coefficientChange
    (D.copyingContextFamilyAt R) (Quiver.Hom.op (homOfLE inside)) theoryIndex)
local notation "contextS" =>
  (CoefficientTheoryFamily.coefficientChange
    (D.copyingContextFamilyAt S) (Quiver.Hom.op (homOfLE inside)) theoryIndex)
local notation "coefficientU" =>
  (Copying.restrictCopyingCoefficients (Selected.theory (U.val theoryIndex)) f.unop)
local notation "coefficientV" =>
  (Copying.restrictCopyingCoefficients (Selected.theory (V.val theoryIndex)) f.unop)

/-- Read the actual native coefficient/context modification in the fixed
meaning categories, with both paths written as their owning semantic functors. -/
def copyingFixedNativeContextInterchange :
    contextR ⋙ coefficientU ≅ coefficientV ⋙ contextS := by
  let point : LocallyDiscrete Iᵒᵖ := .mk (op theoryIndex)
  have restrictR : ((D.copyingContextChange inside R).app point).toFunctor = contextR :=
    (D.copyingContextChange_app inside R theoryIndex).trans
      (D.copyingContextFamilyAt_change inside R theoryIndex).symm
  have restrictS : ((D.copyingContextChange inside S).app point).toFunctor = contextS :=
    (D.copyingContextChange_app inside S theoryIndex).trans
      (D.copyingContextFamilyAt_change inside S theoryIndex).symm
  have changeU : (((D.copyingContextRows U).change f).app point).toFunctor = coefficientU :=
    D.copyingContextFamily_coefficientChange U f theoryIndex
  have changeV : (((D.copyingContextRows V).change f).app point).toFunctor = coefficientV :=
    D.copyingContextFamily_coefficientChange V f theoryIndex
  have actual :
      ((D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f).app point).toFunctor ≅
        (((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S).app point).toFunctor :=
    Cat.Hom.toNatIso (CoefficientTheoryFamily.modificationAt
      (NativeDecoratedTransport.copyingContextScalarModification D inside f) theoryIndex)
  simpa only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    restrictR, restrictS, changeU, changeV] using actual

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J)
  (fixed : K ⥤ CopyingTheory.Models (Selected.theory (V.val theoryIndex)) R.unop)
  {C : Type c} [Groupoid.{hc} C]
  (records : C ⥤ CopyingFixedNativeCompletion R.unop (Selected.theory (V.val theoryIndex)) ι fixed)

local notation "originalReadout" =>
  (Equivalence.functor (nativePrimitiveFixedCompletionEquivalence _
    (copyingFixedNativeHomEquiv R.unop (Selected.theory (V.val theoryIndex))) ι fixed))

/-- On every scheme arrow, the native χ compares the two restorations of the
same primitive Copying completions and their independently selected witnesses. -/
def copyingFixedGivenCoefficientContextSelectorRestoration
    (hinj : Function.Injective ι.obj)
    {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E) :=
  givenCompletionFixedCoefficientContextRestoration ι fixed (records ⋙ originalReadout)
    contextR coefficientU coefficientV contextS
    (copyingFixedNativeContextInterchange D inside f theoryIndex) hinj evaluation selector

end SHIGURE.ConstrainedChanges
end

end
