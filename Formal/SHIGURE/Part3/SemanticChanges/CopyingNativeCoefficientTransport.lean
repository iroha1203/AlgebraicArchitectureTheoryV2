import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeReferencedAction
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeTransport

/-!
# Coefficient transport of the original copying symbols

The pointed model functor uses restriction on the relative Zariski site.
The native pullback squares lift to the referenced categories, so that
the actual mixed comparison is carried by restriction of the original
sheaf maps.
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh m h q q' qh

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms.FixedTheoryInclusions

open OriginalPartII NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J] {U : Theory.{u}}
variable (D : FixedTheoryInclusions J U) {S T : Scheme.{u}} (p : T ⟶ S)
variable (M : CopyingTheory.Models U S)

/-- The actual coefficient change before adding the reference data. -/
def coefficientModels : ModelTransport (D.nativePullbacks S) (D.nativePullbacks T) where
  fixed := Copying.restrictCopyingCoefficients U p
  model a := Copying.restrictCopyingCoefficients (D.theory.obj a) p
  reductSquare a := (CopyingTheory.coefficient_square (D.inclusion a) p).symm
  pullSquare f := CopyingTheory.coefficient_square (D.representative f) p

/-- Restrict the common fixed Law model on the same relative site as both endpoints. -/
abbrev coefficientReference := (D.coefficientModels p).fixed.obj M

/-- The native coefficient square on every referenced model and every
referenced copying morphism. -/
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

private theorem readMappedSquare
    {X₀ Y₀ X₁ Y₁ C₀ C₁ : Type*}
    [Category* X₀] [Category* Y₀] [Category* X₁] [Category* Y₁] [Category* C₀] [Category* C₁]
    (P₀ : Y₀ ⥤ X₀) (P₁ : Y₁ ⥤ X₁) (L : X₀ ⥤ X₁) (R : Y₀ ⥤ Y₁)
    (A₀ : X₀ ⥤ C₀) (B₀ : Y₀ ⥤ C₀) (A₁ : X₁ ⥤ C₁) (B₁ : Y₁ ⥤ C₁)
    (C : C₀ ⥤ C₁) (e : P₀ ⋙ L = R ⋙ P₁)
    (p₀ : P₀ ⋙ A₀ = B₀) (p₁ : P₁ ⋙ A₁ = B₁) (l : L ⋙ A₁ = A₀ ⋙ C) (r : R ⋙ B₁ = B₀ ⋙ C)
    {X : X₀} {Y : Y₀} (h : X ⟶ P₀.obj Y) :
    A₁.map (L.map h ≫ eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y)) =
      eqToHom (Functor.congr_obj l X) ≫ C.map (A₀.map h ≫ eqToHom (Functor.congr_obj p₀ Y)) ≫
        eqToHom (Functor.congr_obj r Y).symm := by
  have read := (eqToHom l).naturality h
  simp only [Functor.comp_map, eqToHom_app] at read
  have tail :
      A₁.map (eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y)) =
        eqToHom (Functor.congr_obj l (P₀.obj Y)) ≫ C.map (eqToHom (Functor.congr_obj p₀ Y)) ≫
          eqToHom (Functor.congr_obj r Y).symm := by
    simp only [eqToHom_map, eqToHom_trans]
  calc
    _ = A₁.map (L.map h) ≫
      (A₁.map (eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y))) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (A₁.map (L.map h) ≫ eqToHom (Functor.congr_obj l (P₀.obj Y))) ≫
          C.map (eqToHom (Functor.congr_obj p₀ Y)) ≫ eqToHom (Functor.congr_obj r Y).symm := by
      rw [tail, Category.assoc]
    _ = _ := by rw [read, Category.assoc, ← Category.assoc (C.map (A₀.map h)), ← Functor.map_comp]

private def carrierTest {a : J} (s : (D.nativeCarriers S).SortType a) :
    (D.nativePullbacks S).Models M a ⥤ Copying.ZariskiSheaf S where
  obj A := A.endpoint.obj.carrier s
  map h := h.val.hom.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem carrierTest_pull {a b : J} (f : a ⟶ b) (s : (D.nativeCarriers S).SortType a) :
    (D.nativePullbacks S).refPull M f ⋙ D.carrierTest M (a := a) s =
      D.carrierTest M (a := b) ((D.representative f).onSort s) :=
  rfl

private theorem carrierTest_coefficient {a : J} (s : (D.nativeCarriers S).SortType a) :
    (D.coefficientModels p).lift (Iso.refl (D.coefficientReference p M)) a ⋙
        D.carrierTest (S := T) (D.coefficientReference p M) (a := a) s =
      D.carrierTest M (a := a) s ⋙ Scheme.zariskiTopology.overMapPullback (Type u) p :=
  rfl

private theorem carrierTest_value {a b : J} (f : a ⟶ b)
    {X : (D.nativePullbacks S).Models M a} {Y : (D.nativePullbacks S).Models M b}
    (h : X ⟶ ((D.nativePullbacks S).refPull M f).obj Y) (s : (D.nativeCarriers S).SortType a) :
    (D.nativeCarriers S).component f (B := Y) h s =
      (D.carrierTest M (a := a) s).map h ≫ eqToHom (Functor.congr_obj (D.carrierTest_pull M f s) Y) :=
  rfl

private theorem evaluatedTransport {K : Type q} {K' : Type q'}
    [Category.{qh} K] [Category.{qh} K']
    {D₀ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {D₁ : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K'}
    {M₀ : K} {M₁ : K'} (V : ModelTransport D₀ D₁) (v : V.fixed.obj M₀ ≅ M₁)
    (P : PrimitiveTheoryMode (D₀.semantics M₀)) (Q : PrimitiveTheoryMode (D₁.semantics M₁))
    {a b : J} (f : a ⟶ b) (A : D₀.Models M₀ a) (B : D₀.Models M₀ b) (H : P.Symbols f A B) :
    Q.evaluate f ((V.lift v a).obj A) ((V.lift v b).obj B) (P.transportSymbols Q (V.strong v) f A B H) =
      (V.lift v a).map (P.evaluate f A B H) ≫ eqToHom (Functor.congr_obj (V.square v f) B) := by
  have checked := P.evaluate_transport Q (V.strong v) f A B H
  rw [V.strong_app_square] at checked
  exact checked

private theorem transportReadComponent {K : Type q} {K' : Type q'}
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
    (H : P.Symbols f A B) :
    R.component f (B := (V.lift v b).obj B)
      (Q.evaluate f ((V.lift v a).obj A) ((V.lift v b).obj B)
        (P.transportSymbols Q (V.strong v) f A B H)) t =
      move (L.component f (B := B) (P.evaluate f A B H) s) := by
  rw [evaluatedTransport V v P Q f A B H]
  exact reads _

private theorem coefficientState_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (h : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) (s : (D.nativeCarriers S).SortType a) :
    let V := D.coefficientModels p
    let v := Iso.refl (D.coefficientReference p M)
    (D.nativeCarriers T).component f (B := (V.lift v b).obj B)
      ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) s =
      (Scheme.zariskiTopology.overMapPullback (Type u) p).map ((D.nativeCarriers S).component f h s) := by
  let V := D.coefficientModels p
  let N := D.coefficientReference p M
  let v := Iso.refl N
  let site := Scheme.zariskiTopology.overMapPullback (Type u) p
  have mapped := readMappedSquare
    ((D.nativePullbacks S).refPull M f) ((D.nativePullbacks T).refPull N f)
    (V.lift v a) (V.lift v b)
    (D.carrierTest M (a := a) s) (D.carrierTest M (a := b) ((D.representative f).onSort s))
    (D.carrierTest N (a := a) s) (D.carrierTest N (a := b) ((D.representative f).onSort s))
    site (V.square v f) (D.carrierTest_pull M f s) (D.carrierTest_pull N f s)
    (D.carrierTest_coefficient p M (a := a) s)
    (D.carrierTest_coefficient p M (a := b) ((D.representative f).onSort s)) h
  have leftCast : eqToHom (Functor.congr_obj (D.carrierTest_coefficient p M (a := a) s) A) =
      𝟙 (site.obj ((D.carrierTest M (a := a) s).obj A)) := rfl
  have rightCast :
      eqToHom (Functor.congr_obj (D.carrierTest_coefficient p M (a := b)
        ((D.representative f).onSort s)) B).symm =
      𝟙 (site.obj ((D.carrierTest M (a := b) ((D.representative f).onSort s)).obj B)) := rfl
  rw [leftCast, rightCast] at mapped
  change (D.nativeCarriers T).component f (B := (V.lift v b).obj B)
    ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) s =
      site.map ((D.nativeCarriers S).component f (B := B) h s)
  rw [D.carrierTest_value (S := T) N f (Y := (V.lift v b).obj B)
    ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) s]
  rw [D.carrierTest_value M f (Y := B) h s]
  simpa only [Category.id_comp, Category.comp_id] using mapped

/-- Coefficient transport on the completed same H is restriction of each
original carrier sheaf map. The actual interchange is identity on these carriers. -/
theorem coefficientSymbols_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) (s : (D.nativeCarriers S).SortType a) :
    D.rawValues T (D.coefficientReference p M) f
      (((D.coefficientModels p).lift (Iso.refl _) a).obj A)
      (((D.coefficientModels p).lift (Iso.refl _) b).obj B)
      (D.coefficientSymbols p M f A B H) s =
    (Scheme.zariskiTopology.overMapPullback (Type u) p).map (D.rawValues S M f A B H s) := by
  let V := D.coefficientModels p
  let N := D.coefficientReference p M
  let v := Iso.refl N
  let changeSheaf := Scheme.zariskiTopology.overMapPullback (Type u) p
  have target := D.evaluate_component T N f ((V.lift v a).obj A) ((V.lift v b).obj B)
    (D.coefficientSymbols p M f A B H) s
  have moved := transportReadComponent V v (D.mode S M) (D.mode T N)
    (D.nativeCarriers S) (D.nativeCarriers T) f A B s s changeSheaf.map
    (fun h => D.coefficientState_component p M f A B h s) H
  have source := congrArg changeSheaf.map (D.evaluate_component S M f A B H s)
  exact target.symm.trans (moved.trans source)

/-- Evaluation and coefficient restriction commute on all mixed objects
and all comparison arrows, using the actual reference image. -/
def coefficientReadout :
    (D.mode S M).transport (D.mode T (D.coefficientReference p M)) (D.coefficientTransport p M) ⋙
      (D.mode T (D.coefficientReference p M)).readout ≅
    (D.mode S M).readout ⋙ mapChanges
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map (D.coefficientTransport p M)) :=
  (D.mode S M).transportReadout (D.mode T (D.coefficientReference p M)) (D.coefficientTransport p M)

end SHIGURE.SemanticChanges.CopyingPrograms.FixedTheoryInclusions
