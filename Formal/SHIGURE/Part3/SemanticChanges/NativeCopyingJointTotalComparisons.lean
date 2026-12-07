import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalCellReadout
import Formal.SHIGURE.Part3.SemanticChanges.StrictRowNaturalityTransport

/-! # Joint coefficient and declaration comparison for original copying changes

The native declaration/scalar square constructs the joint natural comparison
on the actual total functors. Its state and comparison readouts keep both
original endpoints and the whole arrow isomorphism.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory
open CategoryTheory.Bicategory NativeCopyingTotalCellReadout
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Transport four whole native functor equalities before specializing the copying models. -/
private theorem nativeFunctorSquareTransport
    {C₀ C₁ C₂ C₃ : Type (u+1)}
    [Category.{u+1} C₀] [Category.{u+1} C₁] [Category.{u+1} C₂] [Category.{u+1} C₃]
    {F₁ F₁' : C₀ ⥤ C₁} {F₂ F₂' : C₁ ⥤ C₃}
    {G₁ G₁' : C₀ ⥤ C₂} {G₂ G₂' : C₂ ⥤ C₃}
    (left₁ : F₁ = F₁') (left₂ : F₂ = F₂')
    (right₁ : G₁ = G₁') (right₂ : G₂ = G₂')
    (square : F₁' ⋙ F₂' = G₁' ⋙ G₂') : F₁ ⋙ F₂ = G₁ ⋙ G₂ :=
  (congrArg (fun F => F ⋙ F₂) left₁).trans
    ((congrArg (fun F => F₁' ⋙ F) left₂).trans
      (square.trans ((congrArg (fun F => F ⋙ G₂) right₁).trans
        (congrArg (fun F => G₁' ⋙ F) right₂)).symm))

/-- Fix the entire native component equality before using it in strong-transformation naturality. -/
private theorem nativeContextCoefficientComponent {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S)
    (i : LocallyDiscrete Jᵒᵖ) :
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
  have finished := nativeFunctorSquareTransport contextR coefficientU coefficientV contextS
    (SetTheory.copying_context_coefficient_square (inside i.as.unop) f.unop)
  exact finished

/-- Actual sheaf coefficient and declaration reducts generate the original context/scalar modification. -/
private def nativeContextCoefficientModification {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    (D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f) ≅
      ((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S) :=
  Pseudofunctor.StrongTrans.isoMk
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (η := D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f)
    (θ := (D.copyingContextRows V).change f ≫ D.copyingContextChange inside S)
    (fun i => eqToIso (nativeContextCoefficientComponent D inside f i))
    (by
      intro i m h
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        SetTheory.ChosenInterpretations.copyingContextChange, TheoryRows.change_naturality_eqTransport,
        Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- Lift the generated native cell to the same two actual total functor paths. -/
private def totalContextCoefficientSquare {A B C E : TheorySemantics.{j,h,u+1,u+1} J}
    (α : A ⟶ B) (β : B ⟶ E) (γ : A ⟶ C) (δ : C ⟶ E)
    (square : α ≫ β ≅ γ ≫ δ) :
    Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map γ ⋙ Pseudofunctor.CoGrothendieck.map δ :=
  (Pseudofunctor.CoGrothendieck.mapCompIso α β).symm ≪≫
    TotalModificationTransport.mapModificationIso square ≪≫
      Pseudofunctor.CoGrothendieck.mapCompIso γ δ

/-- Keep the complete arrow comparison typed before any concrete native family is substituted. -/
private def wholeFunctorArrowIso {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : L.mapArrow.obj a ≅ M.mapArrow.obj a :=
  Arrow.isoOfNatIso e a

/-- The same-H square as one whole proposition in abstract endpoint categories. -/
private def wholeMapStateSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : Prop :=
  L.map a.hom ≫ e.hom.app a.right = e.hom.app a.left ≫ M.map a.hom

/-- Naturality of the given whole functor isomorphism supplies its complete state square. -/
private theorem wholeMapStateSquare_holds {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : wholeMapStateSquare e a :=
  e.hom.naturality a.hom

/-- Classify the complete Arrow isomorphism generated by the same functor comparison. -/
private def wholeFunctorComparison {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    TotalComparison G (L.map a.hom) (M.map a.hom) :=
  TotalComparison.ofArrowIso (wholeFunctorArrowIso e a)

/-- Reconstructing the independent comparison data returns the same complete Arrow isomorphism. -/
private theorem wholeFunctorComparison_actual {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    (wholeFunctorComparison e a).toArrowIso = wholeFunctorArrowIso e a :=
  TotalComparison.toArrowIso_ofArrowIso _

/-- Name the complete equality before specializing a large native semantic family. -/
private def wholeFunctorComparisonRecovery {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) : Prop :=
    (wholeFunctorComparison e a).toArrowIso = wholeFunctorArrowIso e a

/-- The named recovery proposition is the same full comparison inverse equality. -/
private theorem wholeFunctorComparisonRecovery_holds {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    wholeFunctorComparisonRecovery e a := wholeFunctorComparison_actual e a

/-- Whole naturality at an arbitrary original arrow comparison. -/
private def wholeComparisonSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) {a a' : Arrow C} (g : a ⟶ a') : Prop :=
  L.mapArrow.map g ≫ (wholeFunctorArrowIso e a').hom =
    (wholeFunctorArrowIso e a).hom ≫ M.mapArrow.map g

/-- The whole functor isomorphism is natural on every original Arrow comparison. -/
private theorem wholeComparisonSquare_holds {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) {a a' : Arrow C} (g : a ⟶ a') : wholeComparisonSquare e g :=
  ((Functor.mapArrowFunctor C E).mapIso e).hom.naturality g

/-- The original coefficient/context square acts on the whole native total category.
The modification is generated from the completed SEM-C native functor square. -/
def coefficientContextIso {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b ≅
      coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S :=
  totalContextCoefficientSquare (D.copyingContextChange inside R)
    ((D.copyingContextRows U).change b) ((D.copyingContextRows V).change b)
    (D.copyingContextChange inside S) (nativeContextCoefficientModification D inside b)

/-- The two native paths commute on the same original whole H, including their χ components. -/
theorem coefficientContext_H {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    wholeMapStateSquare (coefficientContextIso D inside b) (toArrow D V R X) :=
  wholeMapStateSquare_holds (coefficientContextIso D inside b) (toArrow D V R X)

/-- Both original endpoints and their whole H define the actual comparison between the two paths. -/
def coefficientContextArrowIso {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :=
  wholeFunctorArrowIso
    (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
    (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- Recover the independent α,β,state isomorphisms and κ-square of that actual path comparison. -/
def coefficientContextComparison {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    TotalComparison (D.copyingModels U S).toPseudoFunctor'
      ((D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b).map (toArrow D V R X).hom)
      ((coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S).map (toArrow D V R X).hom) :=
  wholeFunctorComparison
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- Classification reconstructs the complete same-H comparison, including both inverses. -/
theorem coefficientContextComparison_actual {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    wholeFunctorComparisonRecovery
      (F := (D.copyingModels V R).toPseudoFunctor')
      (G := (D.copyingModels U S).toPseudoFunctor')
      (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
      (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
      (coefficientContextIso D inside b) (toArrow D V R X) :=
  wholeFunctorComparisonRecovery_holds
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- The same total χ is natural in every original independent comparison, with no invertibility condition on H. -/
theorem coefficientContext_allComparisons {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) {X Y : RawChange D V R}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor'
      (toArrow D V R X).hom (toArrow D V R Y).hom) :
    wholeComparisonSquare (coefficientContextIso D inside b) c.toArrowIso.hom :=
  wholeComparisonSquare_holds (coefficientContextIso D inside b) c.toArrowIso.hom

/-- These readouts use the same native cells, not newly selected comparison isomorphisms. -/
private theorem coefficientContext_transport {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) : isoHomTransport (coefficientContextIso D inside b) := by
  have native := isoMk_native_transport
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (α := D.copyingContextChange inside R ≫ (D.copyingContextRows U).change b)
    (β := (D.copyingContextRows V).change b ≫ D.copyingContextChange inside S)
    (nativeContextCoefficientComponent D inside b)
    (fun {i m} h => (nativeContextCoefficientModification D inside b).hom.as.naturality h)
  exact isoHomTransport_trans
    (e := (Pseudofunctor.CoGrothendieck.mapCompIso
      (D.copyingContextChange inside R) ((D.copyingContextRows U).change b)).symm)
    (f := TotalModificationTransport.mapModificationIso (nativeContextCoefficientModification D inside b) ≪≫
      Pseudofunctor.CoGrothendieck.mapCompIso ((D.copyingContextRows V).change b) (D.copyingContextChange inside S))
    (totalMapComp_inv_transport (D.copyingContextChange inside R) ((D.copyingContextRows U).change b))
    (isoHomTransport_trans
      (e := TotalModificationTransport.mapModificationIso (nativeContextCoefficientModification D inside b))
      (f := Pseudofunctor.CoGrothendieck.mapCompIso ((D.copyingContextRows V).change b) (D.copyingContextChange inside S))
      (totalModification_transport (nativeContextCoefficientModification D inside b) native)
      (totalMapComp_transport ((D.copyingContextRows V).change b) (D.copyingContextChange inside S)))

/-- At every original native total object the coefficient/context comparison is equality transport. -/
theorem coefficientContext_app_eqToHom {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (X : TotalCategory (D.copyingModels V R).toPseudoFunctor') :
    ∃ p, (coefficientContextIso D inside b).hom.app X = eqToHom p :=
  coefficientContext_transport D inside b X

/-- The coefficient/context component commutes with the whole original map. -/
abbrev WholeCopyingMapSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : Prop :=
  L.map a.hom ≫ e.hom.app a.right = e.hom.app a.left ≫ M.map a.hom

/-- Evaluating both independent endpoint comparisons recovers the original whole Arrow isomorphism. -/
abbrev WholeCopyingComparisonRecovery {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) : Prop :=
  (TotalComparison.ofArrowIso (F := G) (h := L.map a.hom) (h' := M.map a.hom)
    (Arrow.isoOfNatIso e a)).toArrowIso = Arrow.isoOfNatIso e a

/-- The two mixed routes preserve the original Arrow comparison and its two components. -/
abbrev WholeCopyingComparisonSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) {a a' : Arrow C} (g : a ⟶ a') : Prop :=
  L.mapArrow.map g ≫ (Arrow.isoOfNatIso e a').hom =
    (Arrow.isoOfNatIso e a).hom ≫ M.mapArrow.map g

/-- Expose the state equation of the existing whole-map square at abstract native endpoints. -/
private theorem mapSquare_readout {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} {e : L ≅ M} {a : Arrow C} (h : wholeMapStateSquare e a) :
    WholeCopyingMapSquare e a := h

/-- Expose the existing recovery equation before specializing either native row. -/
private theorem comparisonRecovery_readout {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} {e : L ≅ M} {a : Arrow (TotalCategory F)}
    (h : wholeFunctorComparisonRecovery e a) : WholeCopyingComparisonRecovery e a := h

/-- Expose the naturality equation of the existing whole comparison square. -/
private theorem comparisonSquare_readout {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} {e : L ≅ M} {a a' : Arrow C} {g : a ⟶ a'} (h : wholeComparisonSquare e g) :
    WholeCopyingComparisonSquare e g := h

/-- The two transported images of the same original H satisfy the explicit state equation. -/
theorem coefficientContext_H_map_eq {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    WholeCopyingMapSquare
      (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
      (coefficientContextIso D inside b) (toArrow D V R X) :=
  mapSquare_readout
    (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
    (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
    (e := coefficientContextIso D inside b) (a := toArrow D V R X)
    (coefficientContext_H D inside b X)

/-- Evaluation of the recovered original comparison gives the whole mixed Arrow isomorphism. -/
theorem coefficientContextComparison_toArrowIso_eq {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    WholeCopyingComparisonRecovery
      (F := (D.copyingModels V R).toPseudoFunctor') (G := (D.copyingModels U S).toPseudoFunctor')
      (coefficientContextIso D inside b) (toArrow D V R X) :=
  comparisonRecovery_readout
    (F := (D.copyingModels V R).toPseudoFunctor') (G := (D.copyingModels U S).toPseudoFunctor')
    (e := coefficientContextIso D inside b) (a := toArrow D V R X)
    (coefficientContextComparison_actual D inside b X)

/-- Mixed transport commutes with every original whole Arrow comparison. -/
theorem coefficientContext_allComparisons_mapArrow_eq {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) {X Y : RawChange D V R}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor'
      (toArrow D V R X).hom (toArrow D V R Y).hom) :
    WholeCopyingComparisonSquare
      (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
      (coefficientContextIso D inside b) c.toArrowIso.hom :=
  comparisonSquare_readout
    (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
    (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
    (e := coefficientContextIso D inside b) (g := c.toArrowIso.hom)
    (coefficientContext_allComparisons D inside b c)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
