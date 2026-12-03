import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeReferencedAction
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIICarrierTransport
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Supported declaration restriction of original copying variables

The fixed theory is the initial index of an augmented theory diagram.
Its chosen representatives into the other theories are retained with
their support and composition trees. Restricting the endpoint models uses
the actual named copying reducts on the selected presentations.
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

open DeclarationContext.Selected OriginalPartII NativeTheoryPullbacks CopyingPrograms

variable {J : Type j} [Category.{jh} J] (D : TheoryPresentationData.{u,j,jh} (WithInitial J))
variable (injective : ∀ a : J, Function.Injective (D.representative (WithInitial.homTo a)).onSort)

/-- A closed supported context gives the fixed theory and its retained
interpretations. The fixed triangles use the same retained composite trees
as the theory functor, and uniqueness of the arrows from the fixed index. -/
def copyingContextInclusions (X : D.Ctx) :
    FixedTheoryInclusions J (theory (X.val WithInitial.star)) where
  theory := WithInitial.incl ⋙ D.restrictedTheoryFunctor X
  inclusion a := D.selectedRepresentative X (WithInitial.homTo a)
  injective a := fun _ _ h => Subtype.ext (injective a (congrArg Subtype.val h))
  triangle {a b} f := by
    let F := D.restrictedTheoryFunctor X
    let g := (WithInitial.incl : J ⥤ WithInitial J).map f
    change F.map (WithInitial.homTo a) ≫ F.map g = F.map (WithInitial.homTo b)
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun p => F.map p) (Subsingleton.elim _ _)

variable {X Y : D.Ctx} (inside : X ≤ Y) (S : Scheme.{u})

private theorem named_pullback_square {a b : WithInitial J} (f : a ⟶ b) :
    CopyingTheory.pullback (D.selectedRepresentative Y f) S ⋙ Copying.restrictCopyingPresentation (inside a) S =
      Copying.restrictCopyingPresentation (inside b) S ⋙ CopyingTheory.pullback (D.selectedRepresentative X f) S :=
  CopyingTheory.context_square (inside a) (inside b)
    (D.selectedRepresentative Y f) (D.selectedRepresentative X f)
    (fun _ => Subtype.ext rfl)
    (restrictedInterpretation_formula_inclusion (D.representative f) (inside a) (inside b)
      (X.property.1 f) (Y.property.1 f))

private theorem chosen_pullback (X : D.Ctx) {a b : WithInitial J} (f : a ⟶ b) :
    CopyingTheory.pullback ((D.restrictedTheoryFunctor X).map f).out S =
      CopyingTheory.pullback (D.selectedRepresentative X f) S :=
  CopyingTheory.pullback_equivalent _ _ (Quotient.exact (Quotient.out_eq ((D.restrictedTheoryFunctor X).map f)))

/-- The actual retained copying declarations form both model-level squares,
including the restriction in the shared theory. -/
def copyingContextModels : ModelTransport
    ((D.copyingContextInclusions injective Y).nativePullbacks S)
    ((D.copyingContextInclusions injective X).nativePullbacks S) where
  fixed := Copying.restrictCopyingPresentation (inside WithInitial.star) S
  model a := Copying.restrictCopyingPresentation (inside (WithInitial.of a)) S
  reductSquare a := (D.named_pullback_square inside S (WithInitial.homTo a)).symm
  pullSquare {a b} f := by
    let g := (WithInitial.incl : J ⥤ WithInitial J).map f
    change CopyingTheory.pullback ((D.restrictedTheoryFunctor Y).map g).out S ⋙
      Copying.restrictCopyingPresentation (inside (WithInitial.of a)) S =
      Copying.restrictCopyingPresentation (inside (WithInitial.of b)) S ⋙
        CopyingTheory.pullback ((D.restrictedTheoryFunctor X).map g).out S
    rw [D.chosen_pullback S Y g, D.chosen_pullback S X g]
    exact D.named_pullback_square inside S g

variable (M : CopyingTheory.Models (theory (Y.val WithInitial.star)) S)

/-- The common Law model is restricted on the common selected theory. -/
abbrev copyingContextReference : CopyingTheory.Models (theory (X.val WithInitial.star)) S :=
  (Copying.restrictCopyingPresentation (inside WithInitial.star) S).obj M

/-- The supported restriction of the actual referenced copying theory action. -/
def copyingContextTransport :
    (D.copyingContextInclusions injective Y).nativeSemantics S M ⟶
      (D.copyingContextInclusions injective X).nativeSemantics S (D.copyingContextReference inside S M) :=
  (D.copyingContextModels injective inside S).strong (Iso.refl _)

/-- The retained source sort name, with its original occurrence in the larger presentation. -/
abbrev copyingContextSort (a : J) :=
  (namesOfLE (inside (WithInitial.of a))).onSort

private theorem original_sorts (X : D.Ctx) {a b : J} (f : a ⟶ b) :
    ((D.copyingContextInclusions injective X).representative f).onSort =
      (D.selectedRepresentative X ((WithInitial.incl : J ⥤ WithInitial J).map f)).onSort := by
  let g := (WithInitial.incl : J ⥤ WithInitial J).map f
  exact (show ((D.restrictedTheoryFunctor X).map g).out.Equivalent (D.selectedRepresentative X g) from
    Quotient.exact (Quotient.out_eq ((D.restrictedTheoryFunctor X).map g))).1

/-- The original and selected sort functions fit the same named square
after taking the native quotient representatives. -/
theorem copyingContextSort_square {a b : J} (f : a ⟶ b)
    (s : (signature (X.val (WithInitial.of a))).SortType) :
    ((D.copyingContextInclusions injective Y).representative f).onSort (D.copyingContextSort inside a s) =
      D.copyingContextSort inside b (((D.copyingContextInclusions injective X).representative f).onSort s) := by
  rw [D.original_sorts injective Y f, D.original_sorts injective X f]
  exact Subtype.ext rfl

local notation "L" => D.copyingContextInclusions injective Y
local notation "R" => D.copyingContextInclusions injective X
local notation "N" => D.copyingContextReference inside S M
local notation "V" => D.copyingContextModels injective inside S

/-- Actual support restriction, acting on the original independent variables. -/
abbrev copyingContextSymbols {a b : J} (f : a ⟶ b)
    (A : theoryFiber ((L).nativeSemantics S M) a) (B : theoryFiber ((L).nativeSemantics S M) b)
    (H : ((L).mode S M).Symbols f A B) :=
  ((L).mode S M).transportSymbols ((R).mode S N) (D.copyingContextTransport injective inside S M) f A B H

private def leftCarrier {a : J} (s : ((L).nativeCarriers S).SortType a) :
    ((L).nativePullbacks S).Models M a ⥤ Copying.ZariskiSheaf S where
  obj A := A.endpoint.obj.carrier s
  map h := h.val.hom.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

private def rightCarrier {a : J} (s : ((R).nativeCarriers S).SortType a) :
    ((R).nativePullbacks S).Models N a ⥤ Copying.ZariskiSheaf S where
  obj A := A.endpoint.obj.carrier s
  map h := h.val.hom.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem leftCarrier_pull {a b : J} (f : a ⟶ b) (s : ((L).nativeCarriers S).SortType a) :
    ((L).nativePullbacks S).refPull M f ⋙ D.leftCarrier injective S M (a := a) s =
      D.leftCarrier injective S M (a := b) (((L).representative f).onSort s) :=
  rfl

private theorem rightCarrier_pull {a b : J} (f : a ⟶ b) (s : ((R).nativeCarriers S).SortType a) :
    ((R).nativePullbacks S).refPull N f ⋙ D.rightCarrier injective inside S M (a := a) s =
      D.rightCarrier injective inside S M (a := b) (((R).representative f).onSort s) :=
  rfl

private theorem restrictCarrier {a : J} (s : ((R).nativeCarriers S).SortType a) :
    (V).lift (Iso.refl N) a ⋙ D.rightCarrier injective inside S M (a := a) s =
      D.leftCarrier injective S M (a := a) (D.copyingContextSort inside a s) :=
  rfl

private theorem leftCarrier_value {a b : J} (f : a ⟶ b)
    {A : theoryFiber ((L).nativeSemantics S M) a} {B : theoryFiber ((L).nativeSemantics S M) b}
    (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B) (s : ((L).nativeCarriers S).SortType a) :
    ((L).nativeCarriers S).component f (B := B) h s =
      (D.leftCarrier injective S M (a := a) s).map h ≫
        eqToHom (Functor.congr_obj (D.leftCarrier_pull injective S M f s) B) :=
  rfl

private theorem rightCarrier_value {a b : J} (f : a ⟶ b)
    {A : theoryFiber ((R).nativeSemantics S N) a} {B : theoryFiber ((R).nativeSemantics S N) b}
    (h : A ⟶ (((R).nativePullbacks S).refPull N f).obj B) (s : ((R).nativeCarriers S).SortType a) :
    ((R).nativeCarriers S).component f (B := B) h s =
      (D.rightCarrier injective inside S M (a := a) s).map h ≫
        eqToHom (Functor.congr_obj (D.rightCarrier_pull injective inside S M f s) B) :=
  rfl

private theorem contextState_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber ((L).nativeSemantics S M) a) (B : theoryFiber ((L).nativeSemantics S M) b)
    (h : A ⟶ (((L).nativePullbacks S).refPull M f).obj B) (s : ((R).nativeCarriers S).SortType a) :
    ((R).nativeCarriers S).component f (B := ((V).lift (Iso.refl N) b).obj B)
      (((V).lift (Iso.refl N) a).map h ≫ eqToHom (Functor.congr_obj ((V).square (Iso.refl N) f) B)) s =
    ((L).nativeCarriers S).component f h (D.copyingContextSort inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (D.copyingContextSort_square injective inside f s)) := by
  let s₀ := D.copyingContextSort inside a s
  let t := ((R).representative f).onSort s
  let t₀ := ((L).representative f).onSort s₀
  let v := Iso.refl N
  let q := D.copyingContextSort_square injective inside f s
  have right :
      (V).lift v b ⋙ D.rightCarrier injective inside S M (a := b) t =
        D.leftCarrier injective S M (a := b) t₀ ⋙ 𝟭 (Copying.ZariskiSheaf S) :=
    (D.restrictCarrier injective inside S M (a := b) t).trans
      (congrArg (fun k => D.leftCarrier injective S M (a := b) k) q.symm)
  have mapped := readMappedSquare
    (((L).nativePullbacks S).refPull M f) (((R).nativePullbacks S).refPull N f)
    ((V).lift v a) ((V).lift v b)
    (D.leftCarrier injective S M (a := a) s₀) (D.leftCarrier injective S M (a := b) t₀)
    (D.rightCarrier injective inside S M (a := a) s) (D.rightCarrier injective inside S M (a := b) t)
    (𝟭 (Copying.ZariskiSheaf S)) ((V).square v f)
    (D.leftCarrier_pull injective S M f s₀) (D.rightCarrier_pull injective inside S M f s)
    (D.restrictCarrier injective inside S M (a := a) s) right h
  have leftCast : eqToHom (Functor.congr_obj (D.restrictCarrier injective inside S M (a := a) s) A) =
      𝟙 (A.endpoint.obj.carrier s₀) := rfl
  have rightCast : eqToHom (Functor.congr_obj right B).symm =
      eqToHom (congrArg B.endpoint.obj.carrier q) := rfl
  rw [leftCast, rightCast] at mapped
  change ((R).nativeCarriers S).component f (B := ((V).lift v b).obj B)
      (((V).lift v a).map h ≫ eqToHom (Functor.congr_obj ((V).square v f) B)) s =
    ((L).nativeCarriers S).component f (B := B) h s₀ ≫ eqToHom (congrArg B.endpoint.obj.carrier q)
  rw [D.rightCarrier_value injective inside S M f (B := ((V).lift v b).obj B)
    (((V).lift v a).map h ≫ eqToHom (Functor.congr_obj ((V).square v f) B)) s]
  rw [D.leftCarrier_value injective S M f (B := B) h s₀]
  simpa only [Category.id_comp, CategoryTheory.Functor.id_map] using mapped

/-- At every retained source sort the restricted raw variable assignment
uses the original sheaf map with the named target sort transport. -/
theorem copyingContextSymbols_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber ((L).nativeSemantics S M) a) (B : theoryFiber ((L).nativeSemantics S M) b)
    (H : ((L).mode S M).Symbols f A B) (s : ((R).nativeCarriers S).SortType a) :
    (R).rawValues S N f (((V).lift (Iso.refl _) a).obj A) (((V).lift (Iso.refl _) b).obj B)
      (D.copyingContextSymbols injective inside S M f A B H) s =
    (L).rawValues S M f A B H (D.copyingContextSort inside a s) ≫
      eqToHom (congrArg B.endpoint.obj.carrier (D.copyingContextSort_square injective inside f s)) := by
  let v := Iso.refl N
  let s₀ := D.copyingContextSort inside a s
  let q := D.copyingContextSort_square injective inside f s
  let restrictMap (h : A.endpoint.obj.carrier s₀ ⟶ B.endpoint.obj.carrier (((L).representative f).onSort s₀)) :=
    h ≫ eqToHom (congrArg B.endpoint.obj.carrier q)
  have target := (R).evaluate_component S N f (((V).lift v a).obj A) (((V).lift v b).obj B)
    (D.copyingContextSymbols injective inside S M f A B H) s
  have moved := transportReadComponent V v ((L).mode S M) ((R).mode S N)
    ((L).nativeCarriers S) ((R).nativeCarriers S) f A B s₀ s restrictMap
    (fun h => D.contextState_component injective inside S M f A B h s) H
  have source := congrArg restrictMap ((L).evaluate_component S M f A B H s₀)
  exact target.symm.trans (moved.trans source)

/-- The full original mixed readout is natural under supported copying
declaration restriction. -/
def copyingContextReadout :=
  ((L).mode S M).transportReadout ((R).mode S N) (D.copyingContextTransport injective inside S M)

end SHIGURE.SemanticChanges.TheoryPresentationData
