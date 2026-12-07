import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointTotalCoherence

/-! # Native coefficient/context cells and original decorated strict transport

The model square is generated from the completed native coefficient and context
functors. Original parameter transformations supply only their witness fiber
square and the original extra-rule closure. The whole decorated comparison and
the conditional two-stage strict comparisons are outputs of these constructions.
-/

universe c hc d hd j hj u b hb x e
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section SpecifiedContextScalar

open CategoryTheory.Bicategory

variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)

/-- The actual context/scalar modification is built componentwise from the original native coefficient square. -/
def specifiedContextScalarModification
    {U V : D.ContextFamily}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange D inside R ≫
      ((SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).reindex
        (SHIGURE.SemanticChanges.TensorTheory.Specified.restrictedTheoryFunctor D U).op).change f) ≅
    (((SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).reindex
        (SHIGURE.SemanticChanges.TensorTheory.Specified.restrictedTheoryFunctor D V).op).change f ≫
      SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange D inside S) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun i => eqToIso (Cat.ext
      (SHIGURE.SemanticChanges.TensorTheory.Specified.Context.coefficientSquare (inside i.as.unop) f)))
    (by
      intro i m h
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange, TheoryRows.change,
        Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- Lift the native modification to the entire category, before specializing any model, state or witness. -/
def specifiedContextScalarChi
    {U V : D.ContextFamily}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside R ⋙
      totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily D U) f ≅
    totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily D V) f ⋙
      SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside S :=
  totalSquare
    (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange D inside R)
    (((SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).reindex
      (SHIGURE.SemanticChanges.TensorTheory.Specified.restrictedTheoryFunctor D U).op).change f)
    (((SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).reindex
      (SHIGURE.SemanticChanges.TensorTheory.Specified.restrictedTheoryFunctor D V).op).change f)
    (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange D inside S)
    (specifiedContextScalarModification D inside f)

end SpecifiedContextScalar

section FunctorSquareTransport

variable {C₀ C₁ C₂ C₃ : Type c} [Category.{hc} C₀] [Category.{hc} C₁]
  [Category.{hc} C₂] [Category.{hc} C₃]

/-- Transport a whole functor square using each component equality once, before specializing native model data. -/
private theorem functorSquareTransport
    {F₁ F₁' : C₀ ⥤ C₁} {F₂ F₂' : C₁ ⥤ C₃}
    {G₁ G₁' : C₀ ⥤ C₂} {G₂ G₂' : C₂ ⥤ C₃}
    (left₁ : F₁ = F₁') (left₂ : F₂ = F₂')
    (right₁ : G₁ = G₁') (right₂ : G₂ = G₂')
    (square : F₁' ⋙ F₂' = G₁' ⋙ G₂') : F₁ ⋙ F₂ = G₁ ⋙ G₂ :=
  (congrArg (fun F => F ⋙ F₂) left₁).trans
    ((congrArg (fun F => F₁' ⋙ F) left₂).trans
      (square.trans ((congrArg (fun F => F ⋙ G₂) right₁).trans
        (congrArg (fun F => G₁' ⋙ F) right₂)).symm))

end FunctorSquareTransport

section CopyingContextScalar

open CategoryTheory.Bicategory

variable {K : Type d} [Category.{hd} K] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)

/-- Fix the entire native component equality before using it in strong-transformation naturality. -/
theorem copyingContextScalarComponent {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S)
    (i : LocallyDiscrete Kᵒᵖ) :
    (D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f).app i =
      ((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S).app i := by
  apply Cat.ext
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  have contextR : ((D.copyingContextChange inside R).app i).toFunctor =
      Copying.restrictCopyingPresentation (inside i.as.unop) R.unop :=
    D.copyingContextChange_app inside R i.as.unop
  have contextS : ((D.copyingContextChange inside S).app i).toFunctor =
      Copying.restrictCopyingPresentation (inside i.as.unop) S.unop :=
    D.copyingContextChange_app inside S i.as.unop
  have coefficientU : (((D.copyingContextRows U).change f).app i).toFunctor =
      Copying.restrictCopyingCoefficients
        (DeclarationContext.Selected.theory (U.val i.as.unop)) f.unop :=
    D.copyingContextFamily_coefficientChange U f i.as.unop
  have coefficientV : (((D.copyingContextRows V).change f).app i).toFunctor =
      Copying.restrictCopyingCoefficients
        (DeclarationContext.Selected.theory (V.val i.as.unop)) f.unop :=
    D.copyingContextFamily_coefficientChange V f i.as.unop
  exact functorSquareTransport contextR coefficientU coefficientV contextS
    (SetTheory.copying_context_coefficient_square (inside i.as.unop) f.unop)

/-- Actual sheaf coefficient and declaration reducts generate the original context/scalar modification. -/
def copyingContextScalarModification {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    (D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f) ≅
      ((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun i => eqToIso (copyingContextScalarComponent D inside f i))
    (by
      intro i m h
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        SetTheory.ChosenInterpretations.copyingContextChange, TheoryRows.change,
        Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The native sheaf context/coefficient cell acts on all original models and arbitrary total states. -/
def copyingContextScalarChi {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    D.copyingContextModelRestriction inside R ⋙ totalCoefficientMap (D.copyingContextFamily U) f ≅
      totalCoefficientMap (D.copyingContextFamily V) f ⋙ D.copyingContextModelRestriction inside S :=
  totalSquare (D.copyingContextChange inside R) ((D.copyingContextRows U).change f)
    ((D.copyingContextRows V).change f) (D.copyingContextChange inside S)
    (copyingContextScalarModification D inside f)

end CopyingContextScalar

section SetContextScalar

variable {K : Type d} [Category.{hd} K] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
  {L : Type b} [Category.{hb} L]

/-- Constant native set coefficients commute with the entire declaration reduct by the actual total unity maps. -/
def setContextScalarChi {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {a b : L} (f : a ⟶ b) :
    totalCoefficientMap (constantCoefficientFamily L (D.models V).toPseudoFunctor') f ⋙
        D.contextModelRestriction inside ≅
      D.contextModelRestriction inside ⋙
        totalCoefficientMap (constantCoefficientFamily L (D.models U).toPseudoFunctor') f :=
  Functor.isoWhiskerRight (CoGrothendieck.mapIdIso _) _ ≪≫ Functor.leftUnitor _ ≪≫
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (CoGrothendieck.mapIdIso _).symm

end SetContextScalar

section OriginalContextWitnessCell

variable {C₀ C₁ C₂ C₃ : Type c} [Category.{hc} C₀] [Category.{hc} C₁]
  [Category.{hc} C₂] [Category.{hc} C₃]
  (F₁ : C₀ ⥤ C₁) (F₂ : C₁ ⥤ C₃) (G₁ : C₀ ⥤ C₂) (G₂ : C₂ ⥤ C₃)
  (native : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
  (J₀ : Pseudofunctor (LocallyDiscrete C₀ᵒᵖ) Cat.{hj,j})
  (J₁ : Pseudofunctor (LocallyDiscrete C₁ᵒᵖ) Cat.{hj,j})
  (J₂ : Pseudofunctor (LocallyDiscrete C₂ᵒᵖ) Cat.{hj,j})
  (J₃ : Pseudofunctor (LocallyDiscrete C₃ᵒᵖ) Cat.{hj,j})
  (p₁ : J₀ ⟶ F₁.op.toPseudoFunctor.comp J₁)
  (p₂ : J₁ ⟶ F₂.op.toPseudoFunctor.comp J₃)
  (q₁ : J₀ ⟶ G₁.op.toPseudoFunctor.comp J₂)
  (q₂ : J₂ ⟶ G₂.op.toPseudoFunctor.comp J₃)
  (witness : ∀ x : Records J₀,
    ((recordMap F₂ J₁ J₃ p₂).obj ((recordMap F₁ J₀ J₁ p₁).obj x)).of.fiber ≅
      (J₃.map ((native.app x.of.base).hom.op.toLoc)).toFunctor.obj
        ((recordMap G₂ J₂ J₃ q₂).obj ((recordMap G₁ J₀ J₂ q₁).obj x)).of.fiber)

/-- Paste the original witness component with the generated native context/coefficient comparison. -/
def decoratedSquarePoint (x : Records J₀) :
    (recordMap F₂ J₁ J₃ p₂).obj ((recordMap F₁ J₀ J₁ p₁).obj x) ≅
      (recordMap G₂ J₂ J₃ q₂).obj ((recordMap G₁ J₀ J₂ q₁).obj x) :=
  Core.isoMk ((⟨native.app x.of.base, witness x⟩ :
    TotalEndpointIso J₃
      ((recordMap F₂ J₁ J₃ p₂).obj ((recordMap F₁ J₀ J₁ p₁).obj x)).of
      ((recordMap G₂ J₂ J₃ q₂).obj ((recordMap G₁ J₀ J₂ q₁).obj x)).of).toIso)

/-- Only the original parameter fiber square is supplied; native naturality is generated independently. -/
def decoratedSquare
    (fiberNatural : ∀ {x y : Records J₀} (γ : x ⟶ y),
      HEq (((recordMap F₂ J₁ J₃ p₂).map ((recordMap F₁ J₀ J₁ p₁).map γ) ≫
        (decoratedSquarePoint F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness y).hom).iso.hom.fiber)
        (((decoratedSquarePoint F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness x).hom ≫
          (recordMap G₂ J₂ J₃ q₂).map ((recordMap G₁ J₀ J₂ q₁).map γ)).iso.hom.fiber)) :
    recordMap F₁ J₀ J₁ p₁ ⋙ recordMap F₂ J₁ J₃ p₂ ≅
      recordMap G₁ J₀ J₂ q₁ ⋙ recordMap G₂ J₂ J₃ q₂ :=
  NatIso.ofComponents
    (decoratedSquarePoint F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness)
    (by
      intro x y γ
      apply recordHom_ext _ _ ?_ (fiberNatural γ)
      change F₂.map (F₁.map γ.iso.hom.base) ≫ (native.app y.of.base).hom =
        (native.app x.of.base).hom ≫ G₂.map (G₁.map γ.iso.hom.base)
      exact native.hom.naturality γ.iso.hom.base)

/-- Restrict the generated whole witness square using only the original four extra-rule closure conditions. -/
def admittedDecoratedSquare
    (C₀ C₁ C₂ C₃ : Type c)
    [cat₀ : Category.{hc} C₀] [cat₁ : Category.{hc} C₁]
    [cat₂ : Category.{hc} C₂] [cat₃ : Category.{hc} C₃]
    (F₁ : C₀ ⥤ C₁) (F₂ : C₁ ⥤ C₃) (G₁ : C₀ ⥤ C₂) (G₂ : C₂ ⥤ C₃)
    (native : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
  (J₀ : Pseudofunctor (LocallyDiscrete C₀ᵒᵖ) Cat.{hj,j})
  (J₁ : Pseudofunctor (LocallyDiscrete C₁ᵒᵖ) Cat.{hj,j})
  (J₂ : Pseudofunctor (LocallyDiscrete C₂ᵒᵖ) Cat.{hj,j})
  (J₃ : Pseudofunctor (LocallyDiscrete C₃ᵒᵖ) Cat.{hj,j})
  (p₁ : J₀ ⟶ F₁.op.toPseudoFunctor.comp J₁)
  (p₂ : J₁ ⟶ F₂.op.toPseudoFunctor.comp J₃)
  (q₁ : J₀ ⟶ G₁.op.toPseudoFunctor.comp J₂)
  (q₂ : J₂ ⟶ G₂.op.toPseudoFunctor.comp J₃)
  (witness : ∀ x : Records J₀,
    ((recordMap F₂ J₁ J₃ p₂).obj ((recordMap F₁ J₀ J₁ p₁).obj x)).of.fiber ≅
      (J₃.map ((native.app x.of.base).hom.op.toLoc)).toFunctor.obj
        ((recordMap G₂ J₂ J₃ q₂).obj ((recordMap G₁ J₀ J₂ q₁).obj x)).of.fiber)
    (fiberNatural : ∀ {x y : Records J₀} (γ : x ⟶ y),
      HEq (((recordMap F₂ J₁ J₃ p₂).map ((recordMap F₁ J₀ J₁ p₁).map γ) ≫
        (decoratedSquarePoint F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness y).hom).iso.hom.fiber)
        (((decoratedSquarePoint F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness x).hom ≫
          (recordMap G₂ J₂ J₃ q₂).map ((recordMap G₁ J₀ J₂ q₁).map γ)).iso.hom.fiber))
    (extra₀ : Records J₀ → Prop) (extra₁ : Records J₁ → Prop)
    (extra₂ : Records J₂ → Prop) (extra₃ : Records J₃ → Prop)
    (keep₁ : ∀ x, extra₀ x → extra₁ ((recordMap F₁ J₀ J₁ p₁).obj x))
    (keep₂ : ∀ x, extra₁ x → extra₃ ((recordMap F₂ J₁ J₃ p₂).obj x))
    (keep₃ : ∀ x, extra₀ x → extra₂ ((recordMap G₁ J₀ J₂ q₁).obj x))
    (keep₄ : ∀ x, extra₂ x → extra₃ ((recordMap G₂ J₂ J₃ q₂).obj x)) :
    admittedMap F₁ J₀ J₁ p₁ extra₀ extra₁ keep₁ ⋙ admittedMap F₂ J₁ J₃ p₂ extra₁ extra₃ keep₂ ≅
      admittedMap G₁ J₀ J₂ q₁ extra₀ extra₂ keep₃ ⋙ admittedMap G₂ J₂ J₃ q₂ extra₂ extra₃ keep₄ :=
  NatIso.ofComponents
    (fun x => ObjectProperty.isoMk _
      ((decoratedSquare F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness fiberNatural).app x.obj))
    (by
      intro x y γ
      apply ObjectProperty.hom_ext
      exact (decoratedSquare F₁ F₂ G₁ G₂ native J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness fiberNatural).hom.naturality γ.hom)

end OriginalContextWitnessCell

section NativeDecoratedSquareLift

/-- The exact original four decorations, parameter maps, witness square, all comparisons and extra closures form the result function type.
Naturality is a proof argument used by the constructor; the result type does not depend on its proof value. -/
private def NativeDecoratedSquareResult
    (C₀ C₁ C₂ C₃ : Type c)
    [cat₀ : Category.{hc} C₀] [cat₁ : Category.{hc} C₁]
    [cat₂ : Category.{hc} C₂] [cat₃ : Category.{hc} C₃]
    (F₁ : C₀ ⥤ C₁) (F₂ : C₁ ⥤ C₃) (G₁ : C₀ ⥤ C₂) (G₂ : C₂ ⥤ C₃)
    (native : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) : Type _ :=
  let H₁ := mapChanges F₁
  let H₂ := mapChanges F₂
  let L₁ := mapChanges G₁
  let L₂ := mapChanges G₂
  let cell := (mapChangesComp F₁ F₂).symm ≪≫ mapChangesIso native ≪≫ mapChangesComp G₁ G₂
  ∀
  (J₀ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C₀)ᵒᵖ) Cat.{hj,j})
  (J₁ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C₁)ᵒᵖ) Cat.{hj,j})
  (J₂ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C₂)ᵒᵖ) Cat.{hj,j})
  (J₃ : Pseudofunctor (LocallyDiscrete (ChangeGroupoid C₃)ᵒᵖ) Cat.{hj,j})
  (p₁ : J₀ ⟶ H₁.op.toPseudoFunctor.comp J₁)
  (p₂ : J₁ ⟶ H₂.op.toPseudoFunctor.comp J₃)
  (q₁ : J₀ ⟶ L₁.op.toPseudoFunctor.comp J₂)
  (q₂ : J₂ ⟶ L₂.op.toPseudoFunctor.comp J₃)
  (witness : ∀ x : Records J₀,
    ((recordMap H₂ J₁ J₃ p₂).obj ((recordMap H₁ J₀ J₁ p₁).obj x)).of.fiber ≅
      (J₃.map ((cell.app x.of.base).hom.op.toLoc)).toFunctor.obj
        ((recordMap L₂ J₂ J₃ q₂).obj ((recordMap L₁ J₀ J₂ q₁).obj x)).of.fiber)
    (_ : ∀ {x y : Records J₀} (γ : x ⟶ y),
      HEq (((recordMap H₂ J₁ J₃ p₂).map ((recordMap H₁ J₀ J₁ p₁).map γ) ≫
        (decoratedSquarePoint H₁ H₂ L₁ L₂ cell J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness y).hom).iso.hom.fiber)
        (((decoratedSquarePoint H₁ H₂ L₁ L₂ cell J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness x).hom ≫
          (recordMap L₂ J₂ J₃ q₂).map ((recordMap L₁ J₀ J₂ q₁).map γ)).iso.hom.fiber))
    (extra₀ : Records J₀ → Prop) (extra₁ : Records J₁ → Prop)
    (extra₂ : Records J₂ → Prop) (extra₃ : Records J₃ → Prop)
    (keep₁ : ∀ x, extra₀ x → extra₁ ((recordMap H₁ J₀ J₁ p₁).obj x))
    (keep₂ : ∀ x, extra₁ x → extra₃ ((recordMap H₂ J₁ J₃ p₂).obj x))
    (keep₃ : ∀ x, extra₀ x → extra₂ ((recordMap L₁ J₀ J₂ q₁).obj x))
    (keep₄ : ∀ x, extra₂ x → extra₃ ((recordMap L₂ J₂ J₃ q₂).obj x)),
    admittedMap H₁ J₀ J₁ p₁ extra₀ extra₁ keep₁ ⋙ admittedMap H₂ J₁ J₃ p₂ extra₁ extra₃ keep₂ ≅
      admittedMap L₁ J₀ J₂ q₁ extra₀ extra₂ keep₃ ⋙ admittedMap L₂ J₂ J₃ q₂ extra₂ extra₃ keep₄

/-- Lift an already generated native square before specializing the original decorations and their fiber coherence. -/
private def nativeAdmittedDecoratedSquare
    (C₀ C₁ C₂ C₃ : Type c)
    [cat₀ : Category.{hc} C₀] [cat₁ : Category.{hc} C₁]
    [cat₂ : Category.{hc} C₂] [cat₃ : Category.{hc} C₃]
    (F₁ : C₀ ⥤ C₁) (F₂ : C₁ ⥤ C₃) (G₁ : C₀ ⥤ C₂) (G₂ : C₂ ⥤ C₃)
    (native : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) :
    NativeDecoratedSquareResult.{c, hc, j, hj} C₀ C₁ C₂ C₃ F₁ F₂ G₁ G₂ native :=
  let inner₀ : Category (ChangeGroupoid C₀) := (CategoryTheory.coreCategory (C := Arrow C₀)).toCategory
  let inner₁ : Category (ChangeGroupoid C₁) := (CategoryTheory.coreCategory (C := Arrow C₁)).toCategory
  let inner₂ : Category (ChangeGroupoid C₂) := (CategoryTheory.coreCategory (C := Arrow C₂)).toCategory
  let inner₃ : Category (ChangeGroupoid C₃) := (CategoryTheory.coreCategory (C := Arrow C₃)).toCategory
  fun J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness fiberNatural extra₀ extra₁ extra₂ extra₃ keep₁ keep₂ keep₃ keep₄ =>
    @admittedDecoratedSquare.{max c hc, hc, j, hj}
      (ChangeGroupoid C₀) (ChangeGroupoid C₁) (ChangeGroupoid C₂) (ChangeGroupoid C₃)
      inner₀ inner₁ inner₂ inner₃
      (mapChanges F₁) (mapChanges F₂) (mapChanges G₁) (mapChanges G₂)
      ((mapChangesComp F₁ F₂).symm ≪≫ mapChangesIso native ≪≫ mapChangesComp G₁ G₂)
      J₀ J₁ J₂ J₃ p₁ p₂ q₁ q₂ witness (@fiberNatural)
      extra₀ extra₁ extra₂ extra₃ keep₁ keep₂ keep₃ keep₄

end NativeDecoratedSquareLift

section TensorDecoratedContext

variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
  (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications.{u, d, hd, x} D)

/-- Read native coefficients at a selected context using the same whole model rows as its context reduct. -/
private def tensorContextCoefficientFunctor
    (U : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U R).toPseudoFunctor' ⥤
      TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U S).toPseudoFunctor' :=
  totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily A U) f

/-- Normalize the whole native context/coefficient cell before introducing any original decoration data. -/
private def tensorContextScalarCell
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside R ⋙
      tensorContextCoefficientFunctor A U f ≅
    tensorContextCoefficientFunctor A V f ⋙
      SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside S :=
  tensorContextScalarChi A inside f

/-- Fix the complete result type at the actual native Tensor rows before constructing its parameter-polymorphic function. -/
private def tensorContextDecoratedResult
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Type _ :=
  let C₀ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V R).toPseudoFunctor'
  let C₁ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U R).toPseudoFunctor'
  let C₂ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V S).toPseudoFunctor'
  let C₃ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := tensorContextCoefficientFunctor A U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := tensorContextCoefficientFunctor A V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := tensorContextScalarCell A inside f
  @NativeDecoratedSquareResult.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell


/-- Specialize the original witness square only after fixing all four native categories and functors. -/
def tensorDecoratedContextChi
    {U V : SHIGURE.SemanticChanges.TensorTheory.ChosenContextFamily A}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    tensorContextDecoratedResult.{d, hd, j, hj, u, x} A inside f :=
  let C₀ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V R).toPseudoFunctor'
  let C₁ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U R).toPseudoFunctor'
  let C₂ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V S).toPseudoFunctor'
  let C₃ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category
    (F := (SHIGURE.SemanticChanges.TensorTheory.chosenModels A U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := tensorContextCoefficientFunctor A U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := tensorContextCoefficientFunctor A V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction A inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := tensorContextScalarCell A inside f
  @nativeAdmittedDecoratedSquare.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

end TensorDecoratedContext

section SpecifiedDecoratedContext

variable {K : Type d} [Category.{hd} K] {k : Type u} [CommRing k]
  (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)

/-- The selected whole native model rows fix the coefficient functor before introducing original decorations. -/
private def specifiedContextCoefficientFunctor (U : D.ContextFamily)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U R).toPseudoFunctor' ⥤
      TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U S).toPseudoFunctor' :=
  totalCoefficientMap (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily D U) f

/-- Read the generated whole native cell at these same model rows. -/
private def specifiedContextScalarCell {U V : D.ContextFamily}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside R ⋙ specifiedContextCoefficientFunctor D U f ≅
      specifiedContextCoefficientFunctor D V f ⋙ SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside S :=
  specifiedContextScalarChi D inside f

/-- The original eighteen-argument parameter and extra-rule contract retains arbitrary decoration universes. -/
private def specifiedContextDecoratedResult {U V : D.ContextFamily}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Type _ :=
  let C₀ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V R).toPseudoFunctor'
  let C₁ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U R).toPseudoFunctor'
  let C₂ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V S).toPseudoFunctor'
  let C₃ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := specifiedContextCoefficientFunctor D U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := specifiedContextCoefficientFunctor D V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := specifiedContextScalarCell D inside f
  @NativeDecoratedSquareResult.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

/-- Original parameter witnesses and all comparisons consume the generated actual coefficient/context square. -/
def specifiedDecoratedContextChi {U V : D.ContextFamily}
    (inside : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    specifiedContextDecoratedResult.{d, hd, j, hj, u, x} D inside f :=
  let C₀ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V R).toPseudoFunctor'
  let C₁ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U R).toPseudoFunctor'
  let C₂ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V S).toPseudoFunctor'
  let C₃ := TotalCategory (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels D U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := specifiedContextCoefficientFunctor D U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := specifiedContextCoefficientFunctor D V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction D inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := specifiedContextScalarCell D inside f
  @nativeAdmittedDecoratedSquare.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

end SpecifiedDecoratedContext

section CopyingDecoratedContext

variable {K : Type d} [Category.{hd} K]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)

/-- The selected whole native model rows fix the coefficient functor before introducing original decorations. -/
private def copyingContextCoefficientFunctor (U : D.ClosedContextFamily)
    {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels U S).toPseudoFunctor' :=
  totalCoefficientMap (D.copyingContextFamily U) f

/-- Read the generated whole native cell at these same model rows. -/
private def copyingContextScalarCell {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    D.copyingContextModelRestriction inside R ⋙ copyingContextCoefficientFunctor D U f ≅
      copyingContextCoefficientFunctor D V f ⋙ D.copyingContextModelRestriction inside S :=
  copyingContextScalarChi D inside f

/-- The original eighteen-argument parameter and extra-rule contract retains arbitrary decoration universes. -/
private def copyingContextDecoratedResult {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) : Type _ :=
  let C₀ := TotalCategory (D.copyingModels V R).toPseudoFunctor'
  let C₁ := TotalCategory (D.copyingModels U R).toPseudoFunctor'
  let C₂ := TotalCategory (D.copyingModels V S).toPseudoFunctor'
  let C₃ := TotalCategory (D.copyingModels U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (D.copyingModels V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (D.copyingModels U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (D.copyingModels V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (D.copyingModels U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := D.copyingContextModelRestriction inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := copyingContextCoefficientFunctor D U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := copyingContextCoefficientFunctor D V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := D.copyingContextModelRestriction inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := copyingContextScalarCell D inside f
  @NativeDecoratedSquareResult.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

/-- Original parameter witnesses and all comparisons consume the generated actual coefficient/context square. -/
def copyingDecoratedContextChi {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    copyingContextDecoratedResult.{d, hd, j, hj, u, x} D inside f :=
  let C₀ := TotalCategory (D.copyingModels V R).toPseudoFunctor'
  let C₁ := TotalCategory (D.copyingModels U R).toPseudoFunctor'
  let C₂ := TotalCategory (D.copyingModels V S).toPseudoFunctor'
  let C₃ := TotalCategory (D.copyingModels U S).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (D.copyingModels V R).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (D.copyingModels U R).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (D.copyingModels V S).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (D.copyingModels U S).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := D.copyingContextModelRestriction inside R
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := copyingContextCoefficientFunctor D U f
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := copyingContextCoefficientFunctor D V f
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := D.copyingContextModelRestriction inside S
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := copyingContextScalarCell D inside f
  @nativeAdmittedDecoratedSquare.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

end CopyingDecoratedContext

section SetDecoratedContext

variable {K : Type d} [Category.{hd} K]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)

/-- Set coefficients are the original constant native coefficient functor on the selected total row. -/
private def setContextCoefficientFunctor (U : D.ClosedContextFamily)
    {L : Type b} [Category.{hb} L] {a b : L} (f : a ⟶ b) :
    TotalCategory (D.models U).toPseudoFunctor' ⥤ TotalCategory (D.models U).toPseudoFunctor' :=
  totalCoefficientMap (constantCoefficientFamily L (D.models U).toPseudoFunctor') f

/-- The whole set context cell is generated by actual total unity maps. -/
private def setContextScalarCell {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {L : Type b} [Category.{hb} L] {a b : L} (f : a ⟶ b) :
    setContextCoefficientFunctor D V f ⋙ D.contextModelRestriction inside ≅
      D.contextModelRestriction inside ⋙ setContextCoefficientFunctor D U f :=
  setContextScalarChi D inside f

/-- All original set witnesses and extra closures remain quantified in their original universes. -/
private def setContextDecoratedResult {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {L : Type b} [Category.{hb} L] {a b : L} (f : a ⟶ b) : Type _ :=
  let C₀ := TotalCategory (D.models V).toPseudoFunctor'
  let C₁ := TotalCategory (D.models V).toPseudoFunctor'
  let C₂ := TotalCategory (D.models U).toPseudoFunctor'
  let C₃ := TotalCategory (D.models U).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (D.models V).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (D.models V).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (D.models U).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (D.models U).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := setContextCoefficientFunctor D V f
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := D.contextModelRestriction inside
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := D.contextModelRestriction inside
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := setContextCoefficientFunctor D U f
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := setContextScalarCell D inside f
  @NativeDecoratedSquareResult.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell

/-- The actual set coefficient/context square constructs the complete original admitted decorated comparison. -/
def setDecoratedContextChi {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {L : Type b} [Category.{hb} L] {a b : L} (f : a ⟶ b) :
    setContextDecoratedResult.{d, hd, j, hj, u, b, hb, x} D inside f :=
  let C₀ := TotalCategory (D.models V).toPseudoFunctor'
  let C₁ := TotalCategory (D.models V).toPseudoFunctor'
  let C₂ := TotalCategory (D.models U).toPseudoFunctor'
  let C₃ := TotalCategory (D.models U).toPseudoFunctor'
  let cat₀ : Category C₀ := CoGrothendieck.category (F := (D.models V).toPseudoFunctor')
  let cat₁ : Category C₁ := CoGrothendieck.category (F := (D.models V).toPseudoFunctor')
  let cat₂ : Category C₂ := CoGrothendieck.category (F := (D.models U).toPseudoFunctor')
  let cat₃ : Category C₃ := CoGrothendieck.category (F := (D.models U).toPseudoFunctor')
  let F₁ : @Functor C₀ cat₀ C₁ cat₁ := setContextCoefficientFunctor D V f
  let F₂ : @Functor C₁ cat₁ C₃ cat₃ := D.contextModelRestriction inside
  let G₁ : @Functor C₀ cat₀ C₂ cat₂ := D.contextModelRestriction inside
  let G₂ : @Functor C₂ cat₂ C₃ cat₃ := setContextCoefficientFunctor D U f
  let cell : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂ := setContextScalarCell D inside f
  @nativeAdmittedDecoratedSquare.{_, _, j, hj} C₀ C₁ C₂ C₃ cat₀ cat₁ cat₂ cat₃ F₁ F₂ G₁ G₂ cell
end SetDecoratedContext

section GeneratedStrictConsumers

variable {B : Type b} [Category.{hb} B]

/-- Every independently admitted original record retains its complete groupoid of comparisons. -/
local instance consumerAdmittedFiberGroupoid
    (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
    (D : ParameterData.{max c hc, hc, j, hj, b, hb} (changeFamily F))
    (coherent : ParameterCoherence D) (extra : ∀ a, Records (D.decoration a) → Prop)
    (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x →
      extra b ((recordMap ((changeFamily F).map f.toLoc).toFunctor
        (D.decoration a) (D.decoration b) (D.map f)).obj x)) (a : B) :
    IsGroupoid ((admittedFamily D coherent extra (@keep)).obj ⟨a⟩) :=
  inferInstanceAs (IsGroupoid ((show ObjectProperty (Records (D.decoration a)) from extra a).FullSubcategory))

/-- The full original conditional data form the strict comparison result type, including all fixed identifications and evaluation witnesses. -/
private def NativeStrictResult (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}) : Type _ :=
  ∀ (D : ParameterData.{max c hc, hc, j, hj, b, hb} (changeFamily F))
    (coherent : ParameterCoherence D) (extra : ∀ a, Records (D.decoration a) → Prop)
    (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x →
      extra b ((recordMap ((changeFamily F).map f.toLoc).toFunctor
        (D.decoration a) (D.decoration b) (D.map f)).obj x))
    (side : EndpointChoice)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))
    (E : B ⥤ Type e) (V : Subfunctor E)
    (ev : FamilyComparison (endpointChangeFamily (admittedFamily D coherent extra (@keep))
      (modelComparisonFamily F) ((admittedReadout D coherent extra (@keep)).comp (side.family F))
        (fixedModelPoint fixed)) (discreteValueFamily E)),
    FamilyComparison
      (componentwiseStrictFamily (admittedFamily D coherent extra (@keep))
        (admittedReadout D coherent extra (@keep)) side fixed E V ev)
      (strictConditionalFamily (admittedFamily D coherent extra (@keep))
        (admittedReadout D coherent extra (@keep)) side fixed E V ev)

/-- Both strictification stages consume the generated actual readout and the original full evaluation. -/
private def generatedStrictComparison (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}) :
    NativeStrictResult.{c,hc,j,hj,b,hb,e} F :=
  fun D coherent extra keep side fixed E V ev =>
    componentwiseStrictComparison (admittedFamily D coherent extra (@keep))
      (admittedReadout D coherent extra (@keep)) side fixed E V ev

/-- Direct strict transport keeps the complete independently admitted original record, including its parameter witness. -/
private theorem generatedStrict_record
    (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
    (D : ParameterData.{max c hc, hc, j, hj, b, hb} (changeFamily F))
    (coherent : ParameterCoherence D) (extra : ∀ a, Records (D.decoration a) → Prop)
    (keep : ∀ {a b : B} (f : a ⟶ b) x, extra a x →
      extra b ((recordMap ((changeFamily F).map f.toLoc).toFunctor
        (D.decoration a) (D.decoration b) (D.map f)).obj x))
    (side : EndpointChoice)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily F))
    (E : B ⥤ Type e) (V : Subfunctor E)
    (ev : FamilyComparison (endpointChangeFamily (admittedFamily D coherent extra (@keep))
      (modelComparisonFamily F) ((admittedReadout D coherent extra (@keep)).comp (side.family F))
        (fixedModelPoint fixed)) (discreteValueFamily E))
    {a b : B} (f : a ⟶ b)
    (x : StrictConditionalRecordFiber (admittedFamily D coherent extra (@keep))
      (admittedReadout D coherent extra (@keep)) side fixed E V ev a) :
    (((componentwiseStrictFamily (admittedFamily D coherent extra (@keep))
      (admittedReadout D coherent extra (@keep)) side fixed E V ev).map f.toLoc).toFunctor.obj x).fst.obj.fst.fst =
      ((admittedFamily D coherent extra (@keep)).map f.toLoc).toFunctor.obj x.fst.obj.fst.fst :=
  componentwiseStrictFamily_record (admittedFamily D coherent extra (@keep))
    (admittedReadout D coherent extra (@keep)) side fixed E V ev f x

end GeneratedStrictConsumers

section ActualStrictConsumers

variable {k : Type u} [CommRing k] {K : Type d} [Category.{hd} K]

/-- All actual tensor models and original translated states consume the generated decorated readout and strict transport. -/
def tensorConditionalStrictComparison :
    NativeStrictResult.{_,_,j,hj,_,_,e} (tensorTotalFamily k) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (tensorTotalFamily k)

/-- All actual specified-domain models retain their full domain/value data in the generated strict comparison. -/
def specifiedConditionalStrictComparison :
    NativeStrictResult.{_,_,j,hj,_,_,e} (specifiedTotalFamily k) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (specifiedTotalFamily k)

/-- All original copying sheaf states consume the same original witness comparisons and evaluation data. -/
def copyingConditionalStrictComparison :
    NativeStrictResult.{_,_,j,hj,_,_,e} copyingTotalFamily.{u} :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} copyingTotalFamily.{u}

/-- All original set theory-changing states consume the same full fixed-identification evaluation. -/
def setConditionalStrictComparison (L : Type b) [Category.{hb} L] :
    NativeStrictResult.{_,_,j,hj,_,_,e} (setTotalFamily (B := L)) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (setTotalFamily (B := L))

/-- The whole original Tensor context family acts on strict conditional records and every comparison. -/
def tensorContextConditionalStrictComparison
    {D : SHIGURE.SemanticChanges.TensorTheory.ChosenInterpretations k K}
    (A : SHIGURE.SemanticChanges.TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    (R : CommAlgCat.{u} k) :
    NativeStrictResult.{_,_,j,hj,_,_,e} (tensorContextTotalFamily A R) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (tensorContextTotalFamily A R)

/-- Every supported Specified context retains its original arbitrary indexed identifications in strict transport. -/
def specifiedContextConditionalStrictComparison
    (D : SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    (R : CommAlgCat.{u} k) :
    NativeStrictResult.{_,_,j,hj,_,_,e} (specifiedContextTotalFamily D R) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (specifiedContextTotalFamily D R)

/-- Every supported copying context retains all original sheaf states, witnesses and selected values. -/
def copyingContextConditionalStrictComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
    NativeStrictResult.{_,_,j,hj,_,_,e} (copyingContextTotalFamily D R) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (copyingContextTotalFamily D R)

/-- Every original selected set context consumes both strictification stages without closing the original admission predicate under isomorphism. -/
def setContextConditionalStrictComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K) :
    NativeStrictResult.{_,_,j,hj,_,_,e} (setContextTotalFamily D) :=
  generatedStrictComparison.{_,_,j,hj,_,_,e} (setContextTotalFamily D)

end ActualStrictConsumers

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
