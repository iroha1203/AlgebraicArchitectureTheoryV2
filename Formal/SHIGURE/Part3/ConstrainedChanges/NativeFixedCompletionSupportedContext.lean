import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # Supported declarations in the original fixed completion -/

universe d hd u x j hj k hk c hc ev hev w hw q
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges Opposite
open AlgebraicGeometry PolynomialRealizations

section Set
variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I) (i : I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ D.contextCoefficientFamily.fiber (op V) i)
  {C : Type c} [Groupoid.{hc} C]
  (Raw : D.contextCoefficientFamily.fiber (op V) i →
    D.contextCoefficientFamily.fiber (op V) i → Type q)
  (hom : ∀ X Y, Raw X Y ≃ (X ⟶ Y))
  (records : C ⥤ NativePrimitiveFixedCompletion Raw hom ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- At a fixed chosen Set theory the genuine inclusion of closed contexts
acts on the original native completion and arbitrary selector. -/
def setFixedGivenContextSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport Raw hom ι fixed records hinj evaluation selector
    (D.contextCoefficientFamily.coefficientChange (homOfLE inside).op i)

end Set

section Copying
variable {I : Type d} [Category.{hd} I]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I) (i : I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (D.copyingContextFamilyAt R).fiber (op V) i)
  {C : Type c} [Groupoid.{hc} C]
  (Raw : (D.copyingContextFamilyAt R).fiber (op V) i →
    (D.copyingContextFamilyAt R).fiber (op V) i → Type q)
  (hom : ∀ X Y, Raw X Y ≃ (X ⟶ Y))
  (records : C ⥤ NativePrimitiveFixedCompletion Raw hom ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- At a fixed copying theory the actual supported native sheaf reduct
acts on the original completion and arbitrary selector over any scheme. -/
def copyingFixedGivenContextSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport Raw hom ι fixed records hinj evaluation selector
    ((D.copyingContextFamilyAt R).coefficientChange (homOfLE inside).op i)

end Copying
section Tensor
variable {I : Type d} [Category.{hd} I] {k₀ : Type u} [CommRing k₀]
  {D : TensorTheory.ChosenInterpretations k₀ I}
  (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D) (i : I)
  {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) (R : CommAlgCat.{u} k₀)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (TensorTheory.chosenContextFamily A R).fiber (op V) i)
  {C : Type c} [Groupoid.{hc} C]
  (Raw : (TensorTheory.chosenContextFamily A R).fiber (op V) i →
    (TensorTheory.chosenContextFamily A R).fiber (op V) i → Type q)
  (hom : ∀ X Y, Raw X Y ≃ (X ⟶ Y))
  (records : C ⥤ NativePrimitiveFixedCompletion Raw hom ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- At a fixed tensor theory the original checked declaration reduct acts
on the original native primitive arrows and fixed identification. -/
def tensorFixedGivenContextSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport Raw hom ι fixed records hinj evaluation selector
    ((TensorTheory.chosenContextFamily A R).coefficientChange (homOfLE inside).op i)

end Tensor

section Polynomial
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (i : I) {U V : D.ClosedContextFamily} (inside : U ≤ V) (X : Scheme.{u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (SheafContextFamilies.chosenContextFamily D X).fiber (op V) i)
  {C : Type c} [Groupoid.{hc} C]
  (Raw : (SheafContextFamilies.chosenContextFamily D X).fiber (op V) i →
    (SheafContextFamilies.chosenContextFamily D X).fiber (op V) i → Type q)
  (hom : ∀ X Y, Raw X Y ≃ (X ⟶ Y))
  (records : C ⥤ NativePrimitiveFixedCompletion Raw hom ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The native fixed polynomial sheaf reduct transports the same original
completion and selector over the whole original scheme. -/
def polynomialFixedGivenContextSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport Raw hom ι fixed records hinj evaluation selector
    ((SheafContextFamilies.chosenContextFamily D X).coefficientChange (homOfLE inside).op i)

end Polynomial
end SHIGURE.ConstrainedChanges
end
