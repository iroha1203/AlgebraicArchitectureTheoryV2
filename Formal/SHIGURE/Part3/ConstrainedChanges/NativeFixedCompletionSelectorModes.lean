import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDiagramFamilyModes
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitivePolynomialDiagramMode

/-! # Selector transport on original native fixed-theory completions -/

universe u j hj k hk a ha b hb c hc ev hev w hw q
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section NativeFixed
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  {C : Type c} [Groupoid.{hc} C] (Raw : A → A → Type q)
  (hom : ∀ X Y, Raw X Y ≃ (X ⟶ Y))
  (ι : K ⥤ J) (fixed : K ⥤ A)
  (records : C ⥤ NativePrimitiveFixedCompletion Raw hom ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Build the two actual selector displays by evaluating the original
primitive maps and the original fixed identification at the fixed theory. -/
def nativeFixedGivenCompletionSelectorTransport (H : A ⥤ B) :=
  givenCompletionSelectorTransport ι fixed
    (records ⋙ (nativePrimitiveFixedCompletionEquivalence Raw hom ι fixed).functor)
    hinj evaluation selector H

end NativeFixed

section Set
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {C : Type c} [Groupoid.{hc} C] {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (k₀ : Type u) [CommRing k₀] (T : Theory.{u}) {R S : CommAlgCat.{u} k₀} (f : R ⟶ S)
  (ι : K ⥤ J) (fixed : K ⥤ Model T) (records : C ⥤ PrimitiveFixedCompletion T ι fixed)
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The original Set fixed-theory evaluation and the actual coefficient map
carry each original completion and its selector in the same meaning category. -/
def setFixedGivenCoefficientSelectorTransport :=
  givenCompletionSelectorTransport ι fixed
    (records ⋙ (primitiveFixedDiagramEvaluationEquivalence T ι fixed).functor)
    hinj evaluation selector ((nativeSetDiagramMeaning k₀ T).map f.toLoc).toFunctor

end Set

section Tensor
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {C : Type c} [Groupoid.{hc} C] {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (k₀ : Type u) [CommRing k₀] (T : SHIGURE.SemanticChanges.TensorTheory.Presentation k₀)
  {R S : CommAlgCat.{u} k₀} (f : R ⟶ S)
  (ι : K ⥤ J) (fixed : K ⥤ SHIGURE.SemanticChanges.TensorTheory.Models T R)
  (records : C ⥤ TensorFixedNativeCompletion k₀ R T ι fixed)
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The original tensor fixed-theory primitive linear maps are transported
by actual scalar extension before the selector display is built. -/
def tensorFixedGivenCoefficientSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport _
    (tensorFixedNativeHomEquiv k₀ R T) ι fixed records hinj evaluation selector
    (SHIGURE.SemanticChanges.TensorTheory.coefficientChange T f)

end Tensor

section Copying
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {C : Type c} [Groupoid.{hc} C] {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (T : Theory.{u}) {X Y : Scheme.{u}} (f : Y ⟶ X)
  (ι : K ⥤ J) (fixed : K ⥤ CopyingTheory.Models T X)
  (records : C ⥤ CopyingFixedNativeCompletion X T ι fixed)
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Every scheme arrow uses the existing copying reindexing on the
original fixed-theory primitive sheaf maps and fixed identification. -/
def copyingFixedGivenCoefficientSelectorTransport :=
  nativeFixedGivenCompletionSelectorTransport _
    (copyingFixedNativeHomEquiv X T) ι fixed records hinj evaluation selector
    (Copying.restrictCopyingCoefficients T f)

end Copying

section Polynomial
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {C : Type c} [Groupoid.{hc} C] {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (T : PolynomialTheory.{u}) {R S : CommRingCat.{u}} (f : R ⟶ S)
  (ι : K ⥤ J) (fixed : K ⥤ NaturalModels R T.obj)
  (records : C ⥤ NaturalPolynomialFixedCompletion R T ι fixed)
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The whole original natural polynomial completion and selector are read
with the actual all-algebra coefficient action at the fixed theory. -/
def polynomialFixedGivenCoefficientSelectorTransport :=
  givenCompletionSelectorTransport ι fixed
    (records ⋙ (naturalPolynomialFixedCompletionEquivalence R T ι fixed).functor)
    hinj evaluation selector (polynomialCoefficientFamily.coefficientChange f T)

end Polynomial
end SHIGURE.ConstrainedChanges
end
