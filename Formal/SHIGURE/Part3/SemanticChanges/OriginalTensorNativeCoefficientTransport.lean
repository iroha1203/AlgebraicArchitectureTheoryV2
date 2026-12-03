import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeReferencedAction
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIICarrierTransport

/-!
# Coefficient transport of the original specified tensor symbols

The pointed model functor uses scalar extension of the specified domains.
The native pullback squares lift to the referenced categories, so that
the actual mixed comparison is carried by scalar extension of the original
linear maps.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans TensorProduct

universe u j jh m h q q' qh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal.FixedTheoryInclusions

open OriginalPartII NativeTheoryPullbacks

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
    (x : (referenceCarrier V M a s).obj A) :
    V.component f (B := Y) (g ≫ eqToHom e) s x =
      (transportCarrierCodomain target ((referenceCarrier V M a s).map g)) x := by
  subst Y₀
  have retargeted := congrArg (fun k : A ⟶ (B.refPull M f).obj Y => V.component f (B := Y) k s)
    (Category.comp_id g)
  have projection := referenceCarrier_component V f (A := A) (Y := Y) g s target
  have codomain := transportCarrierCodomain_eq target ((referenceCarrier V M a s).map g)
  exact ConcreteCategory.congr_hom (retargeted.trans (projection.trans codomain)) x

variable {k : Type u} [CommRing k] {U : Specified.Presentation k}
variable (D : FixedTheoryInclusions J U) {S T : CommAlgCat.{u} k} (p : S ⟶ T)
variable (M : Specified.Models U S)

/-- The actual coefficient change before adding the reference data. -/
def coefficientModels : ModelTransport (D.nativePullbacks S) (D.nativePullbacks T) where
  fixed := Specified.coefficientChange U p
  model a := Specified.coefficientChange (D.theory.obj a) p
  reductSquare a := (Specified.coefficient_square (D.inclusion a) p).symm
  pullSquare f := Specified.coefficient_square (D.representative f) p

/-- Extend the common fixed Law model along the same algebra map as both endpoints. -/
abbrev coefficientReference := (D.coefficientModels p).fixed.obj M

/-- The native coefficient square on every referenced model and every
referenced compatible linear map. -/
def coefficientTransport :
    D.nativeSemantics S M ⟶ D.nativeSemantics T (D.coefficientReference p M) :=
  (D.coefficientModels p).strong (Iso.refl _)

/-- The independent variable symbols are carried by the actual coefficient
change at both endpoints and its natural interchange. -/
abbrev coefficientSymbols {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) :=
  (D.mode S M).transportSymbols (D.mode T (D.coefficientReference p M))
    (D.coefficientTransport p M) f A B H

private def tensorCarrierChange : ModuleCat.{u} S ⥤ ModuleCat.{u} T := by
  letI := p.hom.toRingHom.toAlgebra
  exact {
    obj X := ModuleCat.of T (T ⊗[S] X)
    map f := ModuleCat.ofHom (f.hom.baseChange T)
    map_id _ := ModuleCat.hom_ext LinearMap.baseChange_id
    map_comp f g := ModuleCat.hom_ext (LinearMap.baseChange_comp (A := T) f.hom g.hom) }

private theorem coefficientCarrierMap {a : J} {A B : (D.nativePullbacks S).Models M a}
    (h : A ⟶ B) (s : (D.nativeCarriers S).SortType a) :
    (referenceCarrier (D.nativeCarriers T) (D.coefficientReference p M) a s).map
        (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) a).map h) =
      (tensorCarrierChange p).map ((referenceCarrier (D.nativeCarriers S) M a s).map h) :=
  rfl

private theorem coefficientTargetValue {a b : J} (f : a ⟶ b)
    (A : (D.nativePullbacks S).Models M a) (B : (D.nativePullbacks S).Models M b)
    (h : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) (s : (D.nativeCarriers S).SortType a)
    (x : (referenceCarrier (D.nativeCarriers T) (D.coefficientReference p M) a s).obj
      (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) a).obj A)) :
    let V := D.coefficientModels p
    let N := D.coefficientReference p M
    let v := Iso.refl N
    let carrier := referenceCarrier (D.nativeCarriers T) N a s
    (D.nativeCarriers T).component f (B := (V.lift v b).obj B)
      ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) s x =
      (carrier.map ((V.lift v a).map h)) x := by
  let V := D.coefficientModels p
  let N := D.coefficientReference p M
  let v := Iso.refl N
  exact referenceCarrier_retargetValue (D.nativeCarriers T) (M := N) f
    (A := (V.lift v a).obj A) (Y := (V.lift v b).obj B)
    (Y₀ := (V.lift v a).obj (((D.nativePullbacks S).refPull M f).obj B))
    ((V.lift v a).map h) (Functor.congr_obj (V.square v f) B) s rfl x

private theorem coefficientSourceValue {a b : J} (f : a ⟶ b)
    (A : (D.nativePullbacks S).Models M a) (B : (D.nativePullbacks S).Models M b)
    (h : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) (s : (D.nativeCarriers S).SortType a)
    (x : (tensorCarrierChange p).obj ((referenceCarrier (D.nativeCarriers S) M a s).obj A)) :
    let carrier := referenceCarrier (D.nativeCarriers S) M a s
    let extend := tensorCarrierChange p
    (extend.map ((D.nativeCarriers S).component f (B := B) h s)) x =
      (extend.map (carrier.map h)) x := by
  let Y := ((D.nativePullbacks S).refPull M f).obj B
  have readSource := ConcreteCategory.congr_hom (congrArg (tensorCarrierChange p).map
    (referenceCarrier_component (D.nativeCarriers S) f (A := A) (Y := B) h s rfl)) x
  have sourceIdentity := ConcreteCategory.congr_hom (congrArg (tensorCarrierChange p).map
    (Category.comp_id ((referenceCarrier (D.nativeCarriers S) M a s).map (X := A) (Y := Y) h))) x
  exact readSource.trans sourceIdentity

private theorem coefficientState_component {a b : J} (f : a ⟶ b)
    (A : (D.nativePullbacks S).Models M a) (B : (D.nativePullbacks S).Models M b)
    (h : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) (s : (D.nativeCarriers S).SortType a) :
    let V := D.coefficientModels p
    let v := Iso.refl (D.coefficientReference p M)
    (D.nativeCarriers T).component f (B := (V.lift v b).obj B)
      ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) s =
      (tensorCarrierChange p).map ((D.nativeCarriers S).component f (B := B) h s) := by
  refine ConcreteCategory.hom_ext (C := ModuleCat.{u} T) _ _ ?_
  intro x
  have target := D.coefficientTargetValue p M f A B h s x
  have extended := ConcreteCategory.congr_hom
    (D.coefficientCarrierMap p M (a := a) (A := A) (B := ((D.nativePullbacks S).refPull M f).obj B) h s) x
  have source := D.coefficientSourceValue p M f A B h s x
  exact target.trans (extended.trans source.symm)

private theorem tensorCarrierChange_map {X Y : ModuleCat.{u} S} (f : X ⟶ Y) :
    letI := p.hom.toRingHom.toAlgebra
    (tensorCarrierChange p).map f = ModuleCat.ofHom (f.hom.baseChange T) :=
  rfl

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

private theorem coefficientTargetReadout {a b : J} (f : a ⟶ b)
    (A : (D.nativePullbacks S).Models M a) (B : (D.nativePullbacks S).Models M b)
    (H : (D.mode S M).Symbols f A B) (s : (D.nativeCarriers S).SortType a) :
    let V := D.coefficientModels p
    let N := D.coefficientReference p M
    let v := Iso.refl N
    D.rawValues T N f ((V.lift v a).obj A) ((V.lift v b).obj B)
        (D.coefficientSymbols p M f A B H) s =
      (tensorCarrierChange p).map
        ((D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s) := by
  dsimp (config := { beta := false, iota := false, proj := false }) only
  let V := D.coefficientModels p
  let N := D.coefficientReference p M
  let v := Iso.refl N
  let sourceCarriers := D.nativeCarriers S
  let targetCarriers := D.nativeCarriers T
  let A' := (V.lift v a).obj A
  let B' := (V.lift v b).obj B
  let sourceInput := (sourceCarriers.carriers a).obj A.endpoint s
  let sourceOutput := (sourceCarriers.carriers b).obj B.endpoint (sourceCarriers.onSort f s)
  let targetInput := (targetCarriers.carriers a).obj A'.endpoint s
  let targetOutput := (targetCarriers.carriers b).obj B'.endpoint (targetCarriers.onSort f s)
  let move : (sourceInput ⟶ sourceOutput) → (targetInput ⟶ targetOutput) :=
    (tensorCarrierChange p).map (X := sourceInput) (Y := sourceOutput)
  let reads (h : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) :=
    D.coefficientState_component p M (a := a) (b := b) f A B h s
  have transported :
      D.coefficientSymbols p M f A B H =
        (D.mode S M).transportSymbols (D.mode T N) (V.strong v) f A B H := rfl
  have targetEvaluation := D.evaluate_component T (D.coefficientReference p M) (a := a) (b := b) f
    (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) a).obj A)
    (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) b).obj B)
    (D.coefficientSymbols p M f A B H) s
  have sourceMoved :
      move ((D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s) =
        (tensorCarrierChange p).map
          ((D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s) := rfl
  exact transportReadComponentAt
    (D₀ := D.nativePullbacks S) (D₁ := D.nativePullbacks T)
    (C₀ := ModuleCat.{u} S) (C₁ := ModuleCat.{u} T) (M₀ := M) (M₁ := N)
    V v (D.mode S M) (D.mode T N) (D.nativeCarriers S) (D.nativeCarriers T) (a := a) (b := b)
    f A B s s move reads H (D.coefficientSymbols p M f A B H) transported
    (D.rawValues T (D.coefficientReference p M) (a := a) (b := b) f
      (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) a).obj A)
      (((D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) b).obj B)
      (D.coefficientSymbols p M f A B H) s)
    ((tensorCarrierChange p).map
      ((D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s))
    targetEvaluation sourceMoved

private theorem coefficientSourceReadout {a b : J} (f : a ⟶ b)
    (A : (D.nativePullbacks S).Models M a) (B : (D.nativePullbacks S).Models M b)
    (H : (D.mode S M).Symbols f A B) (s : (D.nativeCarriers S).SortType a) :
    letI := p.hom.toRingHom.toAlgebra
    (tensorCarrierChange p).map
        ((D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s) =
      ModuleCat.ofHom ((D.rawValues S M f A B H s).hom.baseChange T) := by
  letI := p.hom.toRingHom.toAlgebra
  have source := congrArg (tensorCarrierChange p).map (D.evaluate_component S M f A B H s)
  exact source.trans (tensorCarrierChange_map p (D.rawValues S M f A B H s))

/-- Coefficient transport on the completed same H is scalar extension of each
original linear carrier map. The actual interchange is identity on these carriers. -/
theorem coefficientSymbols_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) (s : (D.nativeCarriers S).SortType a) :
    letI := p.hom.toRingHom.toAlgebra
    D.rawValues T (D.coefficientReference p M) f
      (((D.coefficientModels p).lift (Iso.refl _) a).obj A)
      (((D.coefficientModels p).lift (Iso.refl _) b).obj B)
      (D.coefficientSymbols p M f A B H) s =
    ModuleCat.ofHom ((D.rawValues S M f A B H s).hom.baseChange T) := by
  exact (D.coefficientTargetReadout p M f A B H s).trans (D.coefficientSourceReadout p M f A B H s)

/-- Evaluation and scalar extension commute on all mixed objects
and all comparison arrows, using the actual reference image. -/
def coefficientReadout :
    (D.mode S M).transport (D.mode T (D.coefficientReference p M)) (D.coefficientTransport p M) ⋙
      (D.mode T (D.coefficientReference p M)).readout ≅
    (D.mode S M).readout ⋙ mapChanges
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map (D.coefficientTransport p M)) :=
  (D.mode S M).transportReadout (D.mode T (D.coefficientReference p M)) (D.coefficientTransport p M)

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal.FixedTheoryInclusions
