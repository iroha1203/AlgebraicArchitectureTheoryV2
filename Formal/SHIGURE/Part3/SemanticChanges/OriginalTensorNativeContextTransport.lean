import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeReferencedAction
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIICarrierTransport
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Supported declaration restriction of original tensor variables

The original tensor terms and the named relation and domain diagrams are
restricted together. Unit and composition use the retained parts of their
actual comparison trees. The initial theory supplies the shared reduct.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh m h q q' qh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

variable {k : Type u} [CommRing k] {I : Type j} [Category.{jh} I]

/-- Chosen interpretation representatives with the original comparison
trees and the names of relation and domain diagrams. -/
structure ChosenTheoryDiagram (I : Type j) [Category.{jh} I] where
  presentation : I → Presentation k
  rep {a b : I} (f : a ⟶ b) : Interpretation (presentation a) (presentation b)
  unit (a : I) : Comparison (rep (𝟙 a)) (Interpretation.id (presentation a))
  comp {a b c : I} (f : a ⟶ b) (g : b ⟶ c) : Comparison (rep (f ≫ g)) ((rep g).comp (rep f))

namespace ChosenTheoryDiagram

variable (D : ChosenTheoryDiagram (k := k) I)

/-- The same diagram on its total tensor syntax and derivation trees. -/
def total : TensorTheory.ChosenInterpretations k I where
  presentation a := (D.presentation a).totalTheory
  rep f := (D.rep f).program
  unit a := (D.unit a).program
  composition f g := (D.comp f g).program

/-- A supported choice of contexts retaining the specified diagrams and
all selected comparison trees. -/
structure Contexts where
  selected (a : I) : Context (D.presentation a)
  supported {a b : I} (f : a ⟶ b) : Supported (D.rep f) (selected a) (selected b)
  unit (a : I) : TensorTheory.ComparisonSupported (D.unit a).program (selected a).total (selected a).total
  comp {a b c : I} (f : a ⟶ b) (g : b ⟶ c) :
    TensorTheory.ComparisonSupported (D.comp f g).program (selected a).total (selected c).total

instance : Preorder D.Contexts where
  le X Y := ∀ a, X.selected a ≤ Y.selected a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g a := (h a).trans (g a)

/-- The same chosen typed program with its supported diagrams. -/
def selectedRep (X : D.Contexts) {a b : I} (f : a ⟶ b) :=
  restrictRepresentative (D.rep f) (X.selected a) (X.selected b) (X.supported f)

/-- The original retained total comparison witnesses, with no change to the
selection of representatives. -/
def selectedTotal (X : D.Contexts) :=
  D.total.restrict (fun a => (X.selected a).total)
    ⟨fun f => (X.supported f).programs, X.unit, fun f g => X.comp f g⟩

/-- The actual restricted quotient theory diagram includes the relation and
partial names, and uses the retained unit and composite witness trees. -/
def selectedTheory (X : D.Contexts) : I ⥤ Presentation k where
  obj a := (X.selected a).selected
  map f := (D.selectedRep X f).arrow
  map_id a := by
    apply Quotient.sound
    refine ⟨⟨(D.selectedTotal X).unit a⟩, ?_, ?_⟩
    · funext n
      exact Subtype.ext (congrFun (D.unit a).relations n.val)
    · funext n
      exact Subtype.ext (congrFun (D.unit a).partials n.val)
  map_comp f g := by
    apply Quotient.sound
    refine ⟨⟨(D.selectedTotal X).composition f g⟩, ?_, ?_⟩
    · funext n
      exact Subtype.ext (congrFun (D.comp f g).relations n.val)
    · funext n
      exact Subtype.ext (congrFun (D.comp f g).partials n.val)

/-- The selected theory rows and the real diagram restriction commute on all
models and morphisms. -/
theorem model_square {X Y : D.Contexts} (inside : X ≤ Y) (R : CommAlgCat.{u} k)
    {a b : I} (f : a ⟶ b) :
    pullback (D.selectedRep Y f) R ⋙ Context.models (inside a) R =
      Context.models (inside b) R ⋙ pullback (D.selectedRep X f) R := by
  change nativeQuotientPullback (D.selectedRep Y f).arrow R ⋙
    nativeQuotientPullback (Context.between (inside a)).arrow R =
    nativeQuotientPullback (Context.between (inside b)).arrow R ⋙
      nativeQuotientPullback (D.selectedRep X f).arrow R
  rw [nativeQuotientPullback_comp, nativeQuotientPullback_comp]
  exact congrArg (fun f => nativeQuotientPullback f R)
    (Context.representativeSquare (D.rep f) (inside a) (inside b) (X.supported f) (Y.supported f))

end ChosenTheoryDiagram
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open OriginalPartII NativeTheoryPullbacks

section CarrierReadout

variable {J : Type j} [Category.{jh} J]

private def referenceCarrier {K : Type q} [Category.{qh} K]
    {B : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {C : Type*} [Category* C] (V : B.CarrierAction C) (M : K) (a : J) (s : V.SortType a) :
    B.Models M a ⥤ C where
  obj A := (V.carriers a).obj A.endpoint s
  map f := (V.carriers a).map f.val s
  map_id A := congrFun ((V.carriers a).map_id A.endpoint) s
  map_comp f g := congrFun ((V.carriers a).map_comp f.val g.val) s

private theorem referenceCarrier_component {K : Type q} [Category.{qh} K]
    {B : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {C : Type*} [Category* C] (V : B.CarrierAction C) {M : K} {a b : J}
    (f : a ⟶ b) {A : B.Models M a} {Y : B.Models M b}
    (g : A ⟶ (B.refPull M f).obj Y) (s : V.SortType a)
    (retained : (referenceCarrier V M a s).obj ((B.refPull M f).obj Y) =
      (referenceCarrier V M b (V.onSort f s)).obj Y) :
    V.component f (B := Y) g s = (referenceCarrier V M a s).map g ≫ eqToHom retained :=
  rfl

private def transportCarrierCodomain {C : Type*} [Category* C] {X Y Y' : C}
    (e : Y = Y') (f : X ⟶ Y) : X ⟶ Y' := by
  cases e
  exact f

private theorem transportCarrierCodomain_eq {C : Type*} [Category* C] {X Y Y' : C}
    (e : Y = Y') (f : X ⟶ Y) :
    f ≫ eqToHom e = transportCarrierCodomain e f := by
  cases e
  exact Category.comp_id f

private theorem referenceCarrier_retargetValue {K : Type q} [Category.{qh} K]
    {B : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {R : Type u} [Ring R] (V : B.CarrierAction (ModuleCat.{u} R)) {M : K} {a b : J}
    (f : a ⟶ b) {A Y₀ : B.Models M a} {Y : B.Models M b} (g : A ⟶ Y₀)
    (e : Y₀ = (B.refPull M f).obj Y) (s : V.SortType a)
    (target : (referenceCarrier V M a s).obj Y₀ = (referenceCarrier V M b (V.onSort f s)).obj Y)
    (sourceMap : (referenceCarrier V M a s).obj A ⟶ (referenceCarrier V M a s).obj Y₀)
    (reads : (referenceCarrier V M a s).map g = sourceMap)
    (x : (referenceCarrier V M a s).obj A) :
    V.component f (B := Y) (g ≫ eqToHom e) s x =
      (transportCarrierCodomain target sourceMap) x := by
  subst sourceMap
  subst Y₀
  have retargeted := congrArg (fun k : A ⟶ (B.refPull M f).obj Y => V.component f (B := Y) k s)
    (Category.comp_id g)
  have projection := referenceCarrier_component V f (A := A) (Y := Y) g s target
  have codomain := transportCarrierCodomain_eq target ((referenceCarrier V M a s).map g)
  exact ConcreteCategory.congr_hom (retargeted.trans (projection.trans codomain)) x

private theorem referenceCarrier_renamedValue {K : Type q} [Category.{qh} K]
    {B : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {R : Type u} [Ring R] (V : B.CarrierAction (ModuleCat.{u} R)) {M : K} {a b : J}
    (f : a ⟶ b) {A : B.Models M a} {Y : B.Models M b}
    (g : A ⟶ (B.refPull M f).obj Y) (s : V.SortType a)
    (retained : (referenceCarrier V M a s).obj ((B.refPull M f).obj Y) =
      (referenceCarrier V M b (V.onSort f s)).obj Y)
    {target : ModuleCat.{u} R} (renamed : (referenceCarrier V M b (V.onSort f s)).obj Y = target)
    (x : (referenceCarrier V M a s).obj A) :
    (V.component f (B := Y) g s ≫ eqToHom renamed) x =
      (transportCarrierCodomain (retained.trans renamed) ((referenceCarrier V M a s).map g)) x := by
  have reading : V.component f (B := Y) g s ≫ eqToHom renamed =
      transportCarrierCodomain (retained.trans renamed) ((referenceCarrier V M a s).map g) := by
    rw [referenceCarrier_component V f g s retained, Category.assoc, eqToHom_trans, transportCarrierCodomain_eq]
  exact ConcreteCategory.congr_hom reading x

private theorem transportReadComponentAt {K : Type q} {K' : Type q'}
    [Category.{qh} K] [Category.{qh} K']
    {D₀ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {D₁ : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K'}
    {C₀ C₁ : Type*} [Category* C₀] [Category* C₁]
    {M₀ : K} {M₁ : K'} (V : ModelTransport D₀ D₁) (v : V.fixed.obj M₀ ≅ M₁)
    (P : PrimitiveTheoryMode (D₀.semantics M₀)) (Q : PrimitiveTheoryMode (D₁.semantics M₁))
    (L : D₀.CarrierAction C₀) (R : D₁.CarrierAction C₁)
    {a b : J} (f : a ⟶ b) (A : D₀.Models M₀ a) (B : D₀.Models M₀ b)
    (s : L.SortType a) (t : R.SortType a)
    (move : ((L.carriers a).obj A.endpoint s ⟶ (L.carriers b).obj B.endpoint (L.onSort f s)) →
      ((R.carriers a).obj ((V.lift v a).obj A).endpoint t ⟶
        (R.carriers b).obj ((V.lift v b).obj B).endpoint (R.onSort f t)))
    (reads : ∀ h : A ⟶ (D₀.refPull M₀ f).obj B,
      R.component f (B := (V.lift v b).obj B)
        ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) t =
        move (L.component f (B := B) h s))
    (H : P.Symbols f A B)
    (Z : Q.Symbols f ((V.lift v a).obj A) ((V.lift v b).obj B))
    (transported : Z = P.transportSymbols Q (V.strong v) f A B H)
    (left right : (R.carriers a).obj ((V.lift v a).obj A).endpoint t ⟶
      (R.carriers b).obj ((V.lift v b).obj B).endpoint (R.onSort f t))
    (targetEvaluation : R.component f (B := (V.lift v b).obj B)
        (Q.evaluate f ((V.lift v a).obj A) ((V.lift v b).obj B) Z) t = left)
    (sourceMoved : move (L.component f (B := B) (P.evaluate f A B H) s) = right) :
    left = right := by
  rw [transported] at targetEvaluation
  exact targetEvaluation.symm.trans
    ((transportReadComponent V v P Q L R f A B s t move reads H).trans sourceMoved)

end CarrierReadout

variable {k : Type u} [CommRing k] {J : Type j} [Category.{jh} J]
variable (D : Specified.ChosenTheoryDiagram (k := k) (WithInitial J))
variable (injective : ∀ a : J, Function.Injective (D.rep (WithInitial.homTo a)).program.onSort)

/-- The actual fixed theory of the context is its initial index. The
retained composite witness proves the triangle with the fixed inclusion. -/
def tensorContextInclusions (X : D.Contexts) :
    FixedTheoryInclusions J (X.selected WithInitial.star).selected where
  theory := WithInitial.incl ⋙ D.selectedTheory X
  inclusion a := D.selectedRep X (WithInitial.homTo a)
  injective a := by
    let f := WithInitial.homTo a
    have hs := (TensorTheory.restrictedPrograms_spec (D.rep f).program
      (X.selected WithInitial.star).total (X.selected (WithInitial.of a)).total (X.supported f).programs).1
    intro s t e
    apply (X.selected WithInitial.star).total.names.property.1
    apply injective a
    exact (hs s).symm.trans
      ((congrArg (X.selected (WithInitial.of a)).total.names.val.onSort e).trans (hs t))
  triangle {a b} f := by
    let F := D.selectedTheory X
    let g := (WithInitial.incl : J ⥤ WithInitial J).map f
    change F.map (WithInitial.homTo a) ≫ F.map g = F.map (WithInitial.homTo b)
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun p => F.map p) (Subsingleton.elim _ _)

variable {X Y : D.Contexts} (inside : X ≤ Y) (S : CommAlgCat.{u} k)

/-- The two native model squares come from actual restriction at the fixed
theory and at each endpoint, including the original support witnesses. -/
def tensorContextModels : ModelTransport
    ((tensorContextInclusions D injective Y).nativePullbacks S)
    ((tensorContextInclusions D injective X).nativePullbacks S) where
  fixed := Specified.Context.models (inside WithInitial.star) S
  model a := Specified.Context.models (inside (WithInitial.of a)) S
  reductSquare a := (D.model_square inside S (WithInitial.homTo a)).symm
  pullSquare {a b} f := by
    let g := (WithInitial.incl : J ⥤ WithInitial J).map f
    change Specified.pullback ((D.selectedTheory Y).map g).out S ⋙
      Specified.Context.models (inside (WithInitial.of a)) S =
      Specified.Context.models (inside (WithInitial.of b)) S ⋙
        Specified.pullback ((D.selectedTheory X).map g).out S
    rw [Specified.nativeQuotientPullback_out, Specified.nativeQuotientPullback_out]
    exact D.model_square inside S g

variable (M : Specified.Models (Y.selected WithInitial.star).selected S)

/-- The actual restriction of the common model in the chosen fixed context. -/
abbrev tensorContextReference : Specified.Models (X.selected WithInitial.star).selected S :=
  (Specified.Context.models (inside WithInitial.star) S).obj M

/-- The strong transformation on the actual referenced selected tensors. -/
def tensorContextTransport :
    (tensorContextInclusions D injective Y).nativeSemantics S M ⟶
      (tensorContextInclusions D injective X).nativeSemantics S (tensorContextReference D inside S M) :=
  (tensorContextModels D injective inside S).strong (Iso.refl _)

/-- The retained sort in the larger specified signature. -/
abbrev tensorContextSort (a : J) :=
  (Specified.Context.between (inside (WithInitial.of a))).program.onSort

private theorem sortEq_specified {P Q : Specified.Presentation k}
    {f g : Specified.Interpretation P Q} (e : f.arrow = g.arrow) :
    f.program.onSort = g.program.onSort := by
  have h : (Specified.interpretationSetoid P Q).r f g := Quotient.exact e
  obtain ⟨w⟩ := h.1
  exact w.sorts

private theorem original_sorts (X : D.Contexts) {a b : J} (f : a ⟶ b) :
    ((tensorContextInclusions D injective X).representative f).program.onSort =
      (D.selectedRep X ((WithInitial.incl : J ⥤ WithInitial J).map f)).program.onSort := by
  let g := (WithInitial.incl : J ⥤ WithInitial J).map f
  exact sortEq_specified (Quotient.out_eq ((D.selectedTheory X).map g))

/-- The named context inclusion commutes with reindexing by the actual
quotient representative of each original interpretation. -/
theorem tensorContextSort_square {a b : J} (f : a ⟶ b)
    (s : (X.selected (WithInitial.of a)).selected.signature.SortType) :
    ((tensorContextInclusions D injective Y).representative f).program.onSort (tensorContextSort D inside a s) =
      tensorContextSort D inside b
        (((tensorContextInclusions D injective X).representative f).program.onSort s) := by
  rw [original_sorts D injective Y f, original_sorts D injective X f]
  let g := (WithInitial.incl : J ⥤ WithInitial J).map f
  exact congrFun (sortEq_specified (Specified.Context.representativeSquare (D.rep g)
    (inside (WithInitial.of a)) (inside (WithInitial.of b)) (X.supported g) (Y.supported g))) s

local notation "L" => tensorContextInclusions D injective Y
local notation "R" => tensorContextInclusions D injective X
local notation "N" => tensorContextReference D inside S M
local notation "V" => tensorContextModels D injective inside S

/-- Actual support restriction, acting on the original independent variables. -/
abbrev tensorContextSymbols {a b : J} (f : a ⟶ b)
    (A : theoryFiber ((L).nativeSemantics S M) a) (B : theoryFiber ((L).nativeSemantics S M) b)
    (H : ((L).mode S M).Symbols f A B) :=
  ((L).mode S M).transportSymbols ((R).mode S N) (tensorContextTransport D injective inside S M) f A B H

private theorem contextTargetValue {a b : J} (f : a ⟶ b)
    (A : ((L).nativePullbacks S).Models M a) (B : ((L).nativePullbacks S).Models M b)
    (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B)
    (s : ((R).nativeCarriers S).SortType a)
    (x : A.endpoint.obj.carrier (tensorContextSort D inside a s)) :
    ((R).nativeCarriers S).component f (B := ((V).lift (Iso.refl N) b).obj B)
      (((V).lift (Iso.refl N) a).map h ≫ eqToHom (Functor.congr_obj ((V).square (Iso.refl N) f) B)) s x =
    (transportCarrierCodomain
      (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s))
      ((referenceCarrier ((L).nativeCarriers S) M a (tensorContextSort D inside a s)).map h)) x := by
  let v := Iso.refl N
  exact referenceCarrier_retargetValue ((R).nativeCarriers S) (M := N) f
    (A := ((V).lift v a).obj A) (Y := ((V).lift v b).obj B)
    (Y₀ := ((V).lift v a).obj ((((L).nativePullbacks S).refPull M f).obj B))
    (((V).lift v a).map h) (Functor.congr_obj ((V).square v f) B) s
    (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s))
    ((referenceCarrier ((L).nativeCarriers S) M a (tensorContextSort D inside a s)).map h) rfl x

private theorem contextSourceValue {a b : J} (f : a ⟶ b)
    (A : ((L).nativePullbacks S).Models M a) (B : ((L).nativePullbacks S).Models M b)
    (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B)
    (s : ((R).nativeCarriers S).SortType a)
    (x : A.endpoint.obj.carrier (tensorContextSort D inside a s)) :
    (((L).nativeCarriers S).component f (B := B) h (tensorContextSort D inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s))) x =
    (transportCarrierCodomain
      (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s))
      ((referenceCarrier ((L).nativeCarriers S) M a (tensorContextSort D inside a s)).map h)) x :=
  referenceCarrier_renamedValue ((L).nativeCarriers S) (M := M) f (A := A) (Y := B)
    h (tensorContextSort D inside a s) rfl
    (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s)) x

private theorem contextState_component {a b : J} (f : a ⟶ b)
    (A : ((L).nativePullbacks S).Models M a) (B : ((L).nativePullbacks S).Models M b)
    (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B) (s : ((R).nativeCarriers S).SortType a) :
    ((R).nativeCarriers S).component f (B := ((V).lift (Iso.refl N) b).obj B)
      (((V).lift (Iso.refl N) a).map h ≫ eqToHom (Functor.congr_obj ((V).square (Iso.refl N) f) B)) s =
    ((L).nativeCarriers S).component f (B := B) h (tensorContextSort D inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s)) := by
  refine ConcreteCategory.hom_ext (C := ModuleCat.{u} S) _ _ ?_
  intro x
  exact (contextTargetValue D injective inside S M f A B h s x).trans
    (contextSourceValue D injective inside S M f A B h s x).symm

private theorem contextSymbolsReadout {a b : J} (f : a ⟶ b)
    (A : ((L).nativePullbacks S).Models M a) (B : ((L).nativePullbacks S).Models M b)
    (H : ((L).mode S M).Symbols f A B) (s : ((R).nativeCarriers S).SortType a) :
    (R).rawValues S N f (((V).lift (Iso.refl _) a).obj A) (((V).lift (Iso.refl _) b).obj B)
      (tensorContextSymbols D injective inside S M f A B H) s =
    (L).rawValues S M f A B H (tensorContextSort D inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s)) := by
  let v := Iso.refl N
  let s₀ := tensorContextSort D inside a s
  let q := tensorContextSort_square D injective inside f s
  let restrictMap (h : A.endpoint.obj.carrier s₀ ⟶ B.endpoint.obj.carrier (((L).representative f).program.onSort s₀)) :=
    h ≫ eqToHom (congrArg B.endpoint.obj.carrier q)
  let reads (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B) :=
    contextState_component D injective inside S M (a := a) (b := b) f A B h s
  have transported :
      tensorContextSymbols D injective inside S M f A B H =
        ((L).mode S M).transportSymbols ((R).mode S N) ((V).strong v) f A B H := rfl
  have targetEvaluation := (R).evaluate_component S N (a := a) (b := b) f
    (((V).lift (Iso.refl _) a).obj A) (((V).lift (Iso.refl _) b).obj B)
    (tensorContextSymbols D injective inside S M f A B H) s
  have sourceMoved := congrArg restrictMap ((L).evaluate_component S M (a := a) (b := b) f A B H s₀)
  exact transportReadComponentAt
    (D₀ := (L).nativePullbacks S) (D₁ := (R).nativePullbacks S)
    (C₀ := ModuleCat.{u} S) (C₁ := ModuleCat.{u} S) (M₀ := M) (M₁ := N)
    V v ((L).mode S M) ((R).mode S N) ((L).nativeCarriers S) ((R).nativeCarriers S) (a := a) (b := b)
    f A B s₀ s restrictMap reads H (tensorContextSymbols D injective inside S M f A B H) transported
    ((R).rawValues S N (a := a) (b := b) f (((V).lift (Iso.refl _) a).obj A) (((V).lift (Iso.refl _) b).obj B)
      (tensorContextSymbols D injective inside S M f A B H) s)
    ((L).rawValues S M f A B H (tensorContextSort D inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s)))
    targetEvaluation sourceMoved

/-- At every retained source sort the restricted raw variable assignment
uses the original linear map with the named target sort transport. -/
theorem tensorContextSymbols_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber ((L).nativeSemantics S M) a) (B : theoryFiber ((L).nativeSemantics S M) b)
    (H : ((L).mode S M).Symbols f A B) (s : ((R).nativeCarriers S).SortType a) :
    (R).rawValues S N f (((V).lift (Iso.refl _) a).obj A) (((V).lift (Iso.refl _) b).obj B)
      (tensorContextSymbols D injective inside S M f A B H) s =
    (L).rawValues S M f A B H (tensorContextSort D inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (tensorContextSort_square D injective inside f s)) := by
  exact contextSymbolsReadout D injective inside S M f A B H s

/-- The full original mixed readout is natural under supported tensor
declaration restriction. -/
def tensorContextReadout :=
  ((L).mode S M).transportReadout ((R).mode S N) (tensorContextTransport D injective inside S M)

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
