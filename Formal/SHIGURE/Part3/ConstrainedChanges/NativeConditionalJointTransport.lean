import Formal.SHIGURE.Part3.ConstrainedChanges.NativeOriginalJointTransport

/-! # Conditional transport of the same generated original records

Only the existing categorical-pullback universal property is adapted below.
Its cospan transformation is generated from the same original record/readout
maps and prescribed endpoint/evaluation components, retaining both witnesses.
-/

universe c₀ c₁ c₂ c₃ c₄ c₅ h₀ h₁ h₂ h₃ h₄ h₅
universe c hc b hb j hj d hd u x
universe sv hv su hu
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalPullbackData
variable {C : Type c₀} [Category.{h₀} C] {M : Type c₁} [Category.{h₁} M]
  {W : Type c₂} [Category.{h₂} W]
  {C' : Type c₃} [Category.{h₃} C'] {M' : Type c₄} [Category.{h₄} M']
  {W' : Type c₅} [Category.{h₅} W']
  {F : C ⥤ M} {G : W ⥤ M} {F' : C' ⥤ M'} {G' : W' ⥤ M'}

/-- Evaluate mathlib's existing cospan-transformation functor at the original pullback square. -/
private def originalPullbackTransport :
    CatCospanTransform F G F' G' ⥤
      (CategoricalPullback F G ⥤ CategoricalPullback F' G') :=
  let X := CategoricalPullback F G
  let original := (CategoricalPullback.functorEquiv F G X).functor.obj (𝟭 X)
  CategoricalPullback.CatCommSqOver.transform X ⋙
    (evaluation _ _).obj original ⋙ (CategoricalPullback.functorEquiv F' G' X).inverse

/-- The first original record is carried by exactly the generated left leg. -/
private theorem originalPullbackTransport_obj_fst
    (ψ : CatCospanTransform F G F' G') (x : CategoricalPullback F G) :
    ((originalPullbackTransport.obj ψ).obj x).fst = ψ.left.obj x.fst := rfl

/-- The independent evaluation witness is carried by exactly the specified right leg. -/
private theorem originalPullbackTransport_obj_snd
    (ψ : CatCospanTransform F G F' G') (x : CategoricalPullback F G) :
    ((originalPullbackTransport.obj ψ).obj x).snd = ψ.right.obj x.snd := rfl

/-- Every original comparison keeps its actual record component after the conditional pullback. -/
private theorem originalPullbackTransport_map_fst
    (ψ : CatCospanTransform F G F' G') {x y : CategoricalPullback F G} (γ : x ⟶ y) :
    ((originalPullbackTransport.obj ψ).map γ).fst = ψ.left.map γ.fst := rfl

/-- Every original comparison keeps its actual evaluation-witness component. -/
private theorem originalPullbackTransport_map_snd
    (ψ : CatCospanTransform F G F' G') {x y : CategoricalPullback F G} (γ : x ⟶ y) :
    ((originalPullbackTransport.obj ψ).map γ).snd = ψ.right.map γ.snd := rfl

/-- Whole comparison cells act on the original record component, including every decorated gamma. -/
private theorem originalPullbackTransport_comparison_fst
    {ψ ψ' : CatCospanTransform F G F' G'} (η : ψ ⟶ ψ') (x : CategoricalPullback F G) :
    ((originalPullbackTransport.map η).app x).fst = η.left.app x.fst := rfl

/-- Whole comparison cells act on the same original witness component. -/
private theorem originalPullbackTransport_comparison_snd
    {ψ ψ' : CatCospanTransform F G F' G'} (η : ψ ⟶ ψ') (x : CategoricalPullback F G) :
    ((originalPullbackTransport.map η).app x).snd = η.right.app x.snd := rfl
/-- The gluing isomorphism is exactly the original identification pasted with both prescribed comparison legs. -/
private theorem originalPullbackTransport_obj_iso
    (ψ : CatCospanTransform F G F' G') (x : CategoricalPullback F G) :
    ((originalPullbackTransport.obj ψ).obj x).iso =
      (ψ.squareLeft.iso.app x.fst).symm ≪≫ ψ.base.mapIso x.iso ≪≫
        ψ.squareRight.iso.app x.snd := by
  apply Iso.ext
  simp [originalPullbackTransport, CategoricalPullback.functorEquiv,
    CategoricalPullback.toCatCommSqOver,
    CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
    CategoricalPullback.CatCommSqOver.transform]

/-- The original evaluation and witness comparison legs generate the second actual pullback transport. -/
private def originalEvaluationTransport
    (endpoint : C ⥤ C') (values : M ⥤ M') (witnesses : W ⥤ W')
    (evaluation : F ⋙ values ≅ endpoint ⋙ F')
    (selected : G ⋙ values ≅ witnesses ⋙ G') :
    CategoricalPullback F G ⥤ CategoricalPullback F' G' :=
  originalPullbackTransport.obj
    { left := endpoint
      base := values
      right := witnesses
      squareLeft := ⟨evaluation⟩
      squareRight := ⟨selected⟩ }
end OriginalPullbackData

section OriginalEndpointData
variable {C : Type c₀} [Category.{h₀} C] {M : Type c₁} [Category.{h₁} M]
  {C' : Type c₃} [Category.{h₃} C'] {M' : Type c₄} [Category.{h₄} M']
  (ΦV : C ⥤ M) (ΦU : C' ⥤ M') (records : C ⥤ C') (models : M ⥤ M')
  (readout : ΦV ⋙ models ≅ records ⋙ ΦU) (fixed : M)

/-- The same generated Φ square transports every specified endpoint to its actual native image. -/
private def originalEndpointTransform :
    CatCospanTransform ΦV ((Functor.const (Discrete PUnit.{1})).obj fixed)
      ΦU ((Functor.const (Discrete PUnit.{1})).obj (models.obj fixed)) where
  left := records
  base := models
  right := 𝟭 _
  squareLeft := ⟨readout⟩
  squareRight := ⟨Functor.constComp (Discrete PUnit.{1}) fixed models ≪≫ (Functor.leftUnitor _).symm⟩

/-- The first genuine pullback is transported using the same record map and original fixed identification. -/
private def originalEndpointTransport :
    EndpointFiber ΦV fixed ⥤ EndpointFiber ΦU (models.obj fixed) :=
  originalPullbackTransport.obj (originalEndpointTransform ΦV ΦU records models readout fixed)

/-- The original α is retained through exactly the prescribed Φ comparison and native image. -/
private theorem originalEndpointTransport_identification (x : EndpointFiber ΦV fixed) :
    ((originalEndpointTransport ΦV ΦU records models readout fixed).obj x).iso =
      (readout.app x.fst).symm ≪≫ models.mapIso x.iso := by
  change ((originalPullbackTransport.obj
    (originalEndpointTransform ΦV ΦU records models readout fixed)).obj x).iso =
      (readout.app x.fst).symm ≪≫ models.mapIso x.iso
  rw [originalPullbackTransport_obj_iso]
  apply Iso.ext
  simp [originalEndpointTransform, Functor.constComp]
end OriginalEndpointData

section SameReadoutAtAnEndpoint
variable {C : Type c₀} [Category.{h₀} C] {D : Type c₃} [Category.{h₃} D]
  {RV : Type c₁} [Category.{h₁} RV] {RU : Type c₄} [Category.{h₄} RU]
  (models : C ⥤ D) (ΦV : RV ⥤ ChangeGroupoid C) (ΦU : RU ⥤ ChangeGroupoid D)
  (records : RV ⥤ RU) (readout : records ⋙ ΦU = ΦV ⋙ mapChanges models)

/-- The same whole Φ readout and actual model functor generate the source or target endpoint square. -/
private def originalEndpointReadoutIso (side : EndpointChoice) :
    (ΦV ⋙ side.functor C) ⋙ models.core ≅ records ⋙ (ΦU ⋙ side.functor D) := by
  have endpoint : mapChanges models ⋙ side.functor D = side.functor C ⋙ models.core := by
    cases side with
    | source => exact mapChanges_source models
    | target => exact mapChanges_target models
  exact Functor.associator ΦV (side.functor C) models.core ≪≫
    Functor.isoWhiskerLeft ΦV (eqToIso endpoint.symm) ≪≫
    (Functor.associator ΦV (mapChanges models) (side.functor D)).symm ≪≫
    Functor.isoWhiskerRight (eqToIso readout.symm) (side.functor D) ≪≫
    Functor.associator records ΦU (side.functor D)
/-- Read the source endpoint of the original whole readout without unfolding a native model family. -/
private theorem originalEndpointReadoutIso_source_hom (x : RV) :
    ((originalEndpointReadoutIso models ΦV ΦU records readout .source).hom.app x) =
      (EndpointChoice.source.functor D).map ((eqToIso readout.symm).hom.app x) := by
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- Read the target endpoint of that same whole readout and its unchanged equality transport. -/
private theorem originalEndpointReadoutIso_target_hom (x : RV) :
    ((originalEndpointReadoutIso models ΦV ΦU records readout .target).hom.app x) =
      (EndpointChoice.target.functor D).map ((eqToIso readout.symm).hom.app x) := by
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

end SameReadoutAtAnEndpoint

section JointGeneralEvaluationPresentation
variable {S : Type c₀} [Category.{h₀} S] {C : Type c₁} [Category.{h₁} C]
  {E : Type c₂} [Category.{h₂} E] {W : Type c₃} [Category.{h₃} W]
  (e : S ≌ C) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The inverse presentation compares evaluation through the actual original counit. -/
private def jointEvaluationCounitIso :
    e.inverse ⋙ (e.functor ⋙ evaluation) ≅ evaluation ⋙ 𝟭 E :=
  NatIso.ofComponents (fun x => evaluation.mapIso (e.counitIso.app x)) (by
    intro x y f
    change evaluation.map ((e.inverse ⋙ e.functor).map f) ≫
        evaluation.map (e.counitIso.hom.app y) =
      evaluation.map (e.counitIso.hom.app x) ≫ evaluation.map f
    rw [← evaluation.map_comp, ← evaluation.map_comp]
    exact congrArg evaluation.map (e.counitIso.hom.naturality f))

/-- An arbitrary selector is pulled back along the same endpoint equivalence, preserving its actual witness object and comparison. -/
private def jointEvaluatedPresentation :
    CategoricalPullback (e.functor ⋙ evaluation) selector ≌
      CategoricalPullback evaluation selector where
  functor := pullbackMap e.functor (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _)
  inverse := pullbackMap e.inverse (𝟭 _) (𝟭 _)
    (jointEvaluationCounitIso e evaluation) (Iso.refl _)
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.unitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]
      rw [← Category.assoc, ← evaluation.map_comp, e.functor_unit_comp,
        evaluation.map_id, Category.id_comp]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.unitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  counitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.counitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.counitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  functor_unitIso_comp := by
    intro x
    apply CategoricalPullback.hom_ext
    · exact e.functor_unit_comp x.fst
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp

/-- The first presentation map retains the entire original selector witness. -/
private theorem jointEvaluatedPresentation_functor_snd
    (x : CategoricalPullback (e.functor ⋙ evaluation) selector) :
    ((jointEvaluatedPresentation e evaluation selector).functor.obj x).snd = x.snd := rfl

/-- Restoration retains the same original witness, including nonunique lifts. -/
private theorem jointEvaluatedPresentation_inverse_snd
    (x : CategoricalPullback evaluation selector) :
    ((jointEvaluatedPresentation e evaluation selector).inverse.obj x).snd = x.snd := rfl

/-- Every original witness comparison is retained by evaluation of the presentation. -/
private theorem jointEvaluatedPresentation_functor_map_snd
    {x y : CategoricalPullback (e.functor ⋙ evaluation) selector} (γ : x ⟶ y) :
    ((jointEvaluatedPresentation e evaluation selector).functor.map γ).snd = γ.snd := rfl

/-- Every original witness comparison is retained by restoration. -/
private theorem jointEvaluatedPresentation_inverse_map_snd
    {x y : CategoricalPullback evaluation selector} (γ : x ⟶ y) :
    ((jointEvaluatedPresentation e evaluation selector).inverse.map γ).snd = γ.snd := rfl
end JointGeneralEvaluationPresentation

open CategoryTheory.Bicategory

section JointPullbackComposition
universe z₀ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈
universe w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈
variable {A₀ : Type z₀} [Category.{w₀} A₀]
  {M₀ : Type z₁} [Category.{w₁} M₀]
  {W₀ : Type z₂} [Category.{w₂} W₀]
  {A₁ : Type z₃} [Category.{w₃} A₁]
  {M₁ : Type z₄} [Category.{w₄} M₁]
  {W₁ : Type z₅} [Category.{w₅} W₁]
  {A₂ : Type z₆} [Category.{w₆} A₂]
  {M₂ : Type z₇} [Category.{w₇} M₂]
  {W₂ : Type z₈} [Category.{w₈} W₂]
  {l₀ : A₀ ⥤ M₀} {r₀ : W₀ ⥤ M₀}
  {l₁ : A₁ ⥤ M₁} {r₁ : W₁ ⥤ M₁}
  {l₂ : A₂ ⥤ M₂} {r₂ : W₂ ⥤ M₂}

/-- Existing mathlib pullback transport differs from pullbackMap only by
identity/associativity padding in its retained gluing isomorphism. -/
private def originalPullbackMapIso
    (ψ : CatCospanTransform l₀ r₀ l₁ r₁) :
    pullbackMap ψ.left ψ.base ψ.right
        ψ.squareLeft.iso.symm ψ.squareRight.iso.symm ≅
      originalPullbackTransport.obj ψ :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      rw [originalPullbackTransport_obj_iso]
      simp [pullbackMap]))
    (by
      intro x y γ
      apply CategoricalPullback.hom_ext
      · change ψ.left.map γ.fst ≫ 𝟙 _ = 𝟙 _ ≫ ψ.left.map γ.fst
        simp
      · change ψ.right.map γ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.right.map γ.snd
        simp)

/-- Only a comparison of two presentations of the EXISTING universal
transport. Both projections of this isomorphism are identities. -/
private def originalPullbackTransportComp
    (ψ : CatCospanTransform l₀ r₀ l₁ r₁)
    (φ : CatCospanTransform l₁ r₁ l₂ r₂) :
    originalPullbackTransport.obj (ψ.comp φ) ≅
      originalPullbackTransport.obj ψ ⋙ originalPullbackTransport.obj φ :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      -- Same calculation as mathlib CatCommSqOver.transformObjComp,
      -- transported through functorEquiv; no family coherence is an input.
      simp [originalPullbackTransport,
        CategoricalPullback.functorEquiv,
        CategoricalPullback.toCatCommSqOver,
        CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
        CategoricalPullback.CatCommSqOver.transform,
        CatCospanTransform.comp, CatCommSq.vComp,
        Functor.map_comp, Category.assoc]))
    (by
      intro x y γ
      apply CategoricalPullback.hom_ext
      · change φ.left.map (ψ.left.map γ.fst) ≫ 𝟙 _ =
          𝟙 _ ≫ φ.left.map (ψ.left.map γ.fst)
        simp
      · change φ.right.map (ψ.right.map γ.snd) ≫ 𝟙 _ =
          𝟙 _ ≫ φ.right.map (ψ.right.map γ.snd)
        simp)
end JointPullbackComposition

section JointFamilyPullbackComparison
universe uL vL uR vR uM vM uL' vL' uR' vR' uM' vM'
variable {B : Type b} [Category.{hb} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{vL,uL}}
  {G : Pseudofunctor (LocallyDiscrete B) Cat.{vR,uR}}
  {H : Pseudofunctor (LocallyDiscrete B) Cat.{vM,uM}}
  {F' : Pseudofunctor (LocallyDiscrete B) Cat.{vL',uL'}}
  {G' : Pseudofunctor (LocallyDiscrete B) Cat.{vR',uR'}}
  {H' : Pseudofunctor (LocallyDiscrete B) Cat.{vM',uM'}}
  (α : FamilyComparison F H) (β : FamilyComparison G H)
  (α' : FamilyComparison F' H') (β' : FamilyComparison G' H')
  (L : FamilyComparison F F') (R : FamilyComparison G G')
  (N : FamilyComparison H H')
  (sL : ∀ a, α.app a ⋙ N.app a ≅ L.app a ⋙ α'.app a)
  (sR : ∀ a, β.app a ⋙ N.app a ≅ R.app a ⋙ β'.app a)

/-- The already existing coefficient cospan. Its square orientation is
opposite to FamilyComparison.naturality. -/
private def coefficientPullbackCospan {a b : B} (f : a ⟶ b) :
    CatCospanTransform (α.app a) (β.app a) (α.app b) (β.app b) where
  left := (F.map f.toLoc).toFunctor
  base := (H.map f.toLoc).toFunctor
  right := (G.map f.toLoc).toFunctor
  squareLeft := ⟨(α.naturality f).symm⟩
  squareRight := ⟨(β.naturality f).symm⟩

/-- Pointwise context cospan, constructed from the existing three family
comparisons and the SAME native readout/evaluation squares. -/
private def contextPullbackCospan (a : B) :
    CatCospanTransform (α.app a) (β.app a) (α'.app a) (β'.app a) where
  left := L.app a
  base := N.app a
  right := R.app a
  squareLeft := ⟨sL a⟩
  squareRight := ⟨sR a⟩

-- These are modification equations for the cospan squares. They must be
-- PROVED at the actual native/readout generation site; they are not
-- additional whole-pullback coherence assumptions. See companion notes.
variable
  (leftSquare : ∀ {a b : B} (f : a ⟶ b),
    ((coefficientPullbackCospan α β f).comp
        (contextPullbackCospan α β α' β' L R N sL sR b)).squareLeft.iso.hom ≫
        Functor.whiskerRight (L.naturality f).hom (α'.app b) =
      Functor.whiskerLeft (α.app a) (N.naturality f).hom ≫
        ((contextPullbackCospan α β α' β' L R N sL sR a).comp
          (coefficientPullbackCospan α' β' f)).squareLeft.iso.hom)
  (rightSquare : ∀ {a b : B} (f : a ⟶ b),
    ((coefficientPullbackCospan α β f).comp
        (contextPullbackCospan α β α' β' L R N sL sR b)).squareRight.iso.hom ≫
        Functor.whiskerRight (R.naturality f).hom (β'.app b) =
      Functor.whiskerLeft (β.app a) (N.naturality f).hom ≫
        ((contextPullbackCospan α β α' β' L R N sL sR a).comp
          (coefficientPullbackCospan α' β' f)).squareRight.iso.hom)

/-- Cospan naturality assembled using mathlib's existing constructor. -/
private def pullbackCospanNaturality {a b : B} (f : a ⟶ b) :
    (coefficientPullbackCospan α β f).comp
        (contextPullbackCospan α β α' β' L R N sL sR b) ≅
      (contextPullbackCospan α β α' β' L R N sL sR a).comp
        (coefficientPullbackCospan α' β' f) :=
  CatCospanTransform.mkIso (L.naturality f) (R.naturality f)
    (N.naturality f) (leftSquare f) (rightSquare f)

/-- The comparison is between the ACTUAL existing twoPullbackTransport
functors, not just their pointwise object maps. -/
private def originalPullbackNaturality {a b : B} (f : a ⟶ b) :
    twoPullbackTransport F G H α β f ⋙
        originalPullbackTransport.obj
          (contextPullbackCospan α β α' β' L R N sL sR b) ≅
      originalPullbackTransport.obj
          (contextPullbackCospan α β α' β' L R N sL sR a) ⋙
        twoPullbackTransport F' G' H' α' β' f :=
  Functor.isoWhiskerRight (originalPullbackMapIso (coefficientPullbackCospan α β f))
      (originalPullbackTransport.obj
        (contextPullbackCospan α β α' β' L R N sL sR b)) ≪≫
    (originalPullbackTransportComp (coefficientPullbackCospan α β f)
      (contextPullbackCospan α β α' β' L R N sL sR b)).symm ≪≫
    originalPullbackTransport.mapIso
      (pullbackCospanNaturality α β α' β' L R N sL sR leftSquare rightSquare f) ≪≫
    originalPullbackTransportComp
      (contextPullbackCospan α β α' β' L R N sL sR a)
      (coefficientPullbackCospan α' β' f) ≪≫
    Functor.isoWhiskerLeft
      (originalPullbackTransport.obj
        (contextPullbackCospan α β α' β' L R N sL sR a))
      (originalPullbackMapIso (coefficientPullbackCospan α' β' f)).symm

/-- Each projection retains the original left naturality component.
The simp calculation only removes identity projection components. -/
private theorem originalPullbackNaturality_fst {a b : B} (f : a ⟶ b)
    (x : TwoPullbackFiber F G H α β a) :
    ((originalPullbackNaturality α β α' β' L R N sL sR
      leftSquare rightSquare f).hom.app x).fst =
      (L.naturality f).hom.app x.fst := by
  simp [originalPullbackNaturality, originalPullbackMapIso,
    originalPullbackTransportComp, pullbackCospanNaturality,
    originalPullbackTransport,
    CategoricalPullback.functorEquiv,
    CategoricalPullback.toCatCommSqOver,
    CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
    CategoricalPullback.CatCommSqOver.transform]
  change 𝟙 _ ≫ (L.naturality f).hom.app x.fst =
    (L.naturality f).hom.app x.fst
  exact @Category.id_comp (F'.obj ⟨b⟩) (Cat.str (F'.obj ⟨b⟩)) _ _
    ((L.naturality f).hom.app x.fst)

/-- The comparison retains the same original right-hand naturality component. -/
private theorem originalPullbackNaturality_snd {a b : B} (f : a ⟶ b)
    (x : TwoPullbackFiber F G H α β a) :
    ((originalPullbackNaturality α β α' β' L R N sL sR
      leftSquare rightSquare f).hom.app x).snd =
      (R.naturality f).hom.app x.snd := by
  simp [originalPullbackNaturality, originalPullbackMapIso,
    originalPullbackTransportComp, pullbackCospanNaturality,
    originalPullbackTransport,
    CategoricalPullback.functorEquiv,
    CategoricalPullback.toCatCommSqOver,
    CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
    CategoricalPullback.CatCommSqOver.transform]
  change 𝟙 _ ≫ (R.naturality f).hom.app x.snd =
    (R.naturality f).hom.app x.snd
  exact @Category.id_comp (G'.obj ⟨b⟩) (Cat.str (G'.obj ⟨b⟩)) _ _
    ((R.naturality f).hom.app x.snd)

/-- No unit/composition equation of the resulting pullback comparison is an
input. They follow from L/R after the two jointly faithful projections.
N is used to construct the retained gluing isomorphism and its square. -/
private def originalPullbackFamilyComparison :
    FamilyComparison (twoPullbackFamily F G H α β)
      (twoPullbackFamily F' G' H' α' β') where
  app a := originalPullbackTransport.obj
    (contextPullbackCospan α β α' β' L R N sL sR a)
  naturality f :=
    originalPullbackNaturality α β α' β' L R N sL sR leftSquare rightSquare f
  unit a x := by
    apply CategoricalPullback.hom_ext
    · change ((originalPullbackNaturality α β α' β' L R N sL sR
        leftSquare rightSquare (𝟙 a)).hom.app x).fst ≫
          (Cat.Hom.toNatIso (F'.mapId ⟨a⟩)).hom.app ((L.app a).obj x.fst) =
        (L.app a).map ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).hom.app x.fst)
      rw [originalPullbackNaturality_fst]
      exact L.unit a x.fst
    · change ((originalPullbackNaturality α β α' β' L R N sL sR
        leftSquare rightSquare (𝟙 a)).hom.app x).snd ≫
          (Cat.Hom.toNatIso (G'.mapId ⟨a⟩)).hom.app ((R.app a).obj x.snd) =
        (R.app a).map ((Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app x.snd)
      rw [originalPullbackNaturality_snd]
      exact R.unit a x.snd
  composition := by
    intro a b c f g x
    apply CategoricalPullback.hom_ext
    · change ((originalPullbackNaturality α β α' β' L R N sL sR
        leftSquare rightSquare (f ≫ g)).hom.app x).fst ≫
          (Cat.Hom.toNatIso (F'.mapComp f.toLoc g.toLoc)).hom.app ((L.app a).obj x.fst) =
        (L.app c).map ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).hom.app x.fst) ≫
          ((originalPullbackNaturality α β α' β' L R N sL sR
            leftSquare rightSquare g).hom.app
            ((twoPullbackTransport F G H α β f).obj x)).fst ≫
          (F'.map g.toLoc).toFunctor.map
            (((originalPullbackNaturality α β α' β' L R N sL sR
              leftSquare rightSquare f).hom.app x).fst)
      simp only [originalPullbackNaturality_fst]
      exact L.composition f g x.fst
    · change ((originalPullbackNaturality α β α' β' L R N sL sR
        leftSquare rightSquare (f ≫ g)).hom.app x).snd ≫
          (Cat.Hom.toNatIso (G'.mapComp f.toLoc g.toLoc)).hom.app ((R.app a).obj x.snd) =
        (R.app c).map ((Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app x.snd) ≫
          ((originalPullbackNaturality α β α' β' L R N sL sR
            leftSquare rightSquare g).hom.app
            ((twoPullbackTransport F G H α β f).obj x)).snd ≫
          (G'.map g.toLoc).toFunctor.map
            (((originalPullbackNaturality α β α' β' L R N sL sR
              leftSquare rightSquare f).hom.app x).snd)
      simp only [originalPullbackNaturality_snd]
      exact R.composition f g x.snd
end JointFamilyPullbackComparison


section JointModelCore

variable {B : Type b} [Category.{hb} B]
  {FV : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  {FU : Pseudofunctor (LocallyDiscrete B) Cat.{h₃,c₃}}

/-- The same native comparison acts on complete model cores, retaining its original unit and tower. -/
private def modelCoreJointComparison (H : FamilyComparison FV FU) :
    FamilyComparison (modelComparisonFamily FV) (modelComparisonFamily FU) where
  app a := (H.app a).core
  naturality {a b} f :=
    (Functor.coreComp (FV.map f.toLoc).toFunctor (H.app b)).symm ≪≫
      (H.naturality f).core ≪≫
        Functor.coreComp (H.app a) (FU.map f.toLoc).toFunctor
  unit a x := by
    apply Core.hom_ext
    simpa [modelComparisonFamily, Functor.coreComp, Functor.coreId]
      using H.unit a x.of
  composition := by
    intro a b c f g x
    apply Core.hom_ext
    simpa [modelComparisonFamily, Functor.coreComp, Functor.coreId]
      using H.composition f g x.of

/-- Composition in the exact generated model-core fiber reads as the original model composition. -/
private theorem modelComparisonFamily_comp_hom (a : B)
    {x y z : (modelComparisonFamily FV).obj ⟨a⟩} (γ : x ⟶ y) (δ : y ⟶ z) :
    (γ ≫ δ).iso.hom = γ.iso.hom ≫ δ.iso.hom := rfl

/-- The native functor reads the same underlying complete model arrow in its exact generated core fiber. -/
private theorem modelCoreJointComparison_map_hom (H : FamilyComparison FV FU) (a : B)
    {x y : (modelComparisonFamily FV).obj ⟨a⟩} (γ : x ⟶ y) :
    (((modelCoreJointComparison H).app a).map γ).iso.hom =
      (H.app a).map γ.iso.hom := rfl

/-- Coefficient transport in the exact generated core retains the same original model arrow. -/
private theorem modelComparisonFamily_map_hom {a b : B} (f : a ⟶ b)
    {x y : (modelComparisonFamily FV).obj ⟨a⟩} (γ : x ⟶ y) :
    (((modelComparisonFamily FV).map f.toLoc).toFunctor.map γ).iso.hom =
      (FV.map f.toLoc).toFunctor.map γ.iso.hom := rfl

/-- The model-core naturality component is exactly the original native comparison. -/
private theorem modelCoreJointComparison_naturality
    (H : FamilyComparison FV FU) {a b : B} (f : a ⟶ b)
    (x : ModelGroupoid (FV.obj ⟨a⟩)) :
    (((modelCoreJointComparison H).naturality f).hom.app x).iso.hom =
      (H.naturality f).hom.app x.of := by
  simp [modelCoreJointComparison, Functor.coreComp]
  change (𝟙 _ ≫ (H.naturality f).core.hom.app x).iso.hom =
    (H.naturality f).hom.app x.of
  exact (congrArg (fun γ => γ.iso.hom)
    (@Category.id_comp (ModelGroupoid (FU.obj ⟨b⟩)) inferInstance _ _
      ((H.naturality f).core.hom.app x))).trans rfl

-- Fixed endpoint in the target is the actual image of the ORIGINAL whole
-- fixed family, not an independently chosen pointwise image without coherence.
/-- The target fixed family is the image of the same original specified fixed family. -/
private def imageFixedJoint (H : FamilyComparison FV FU)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B))
      (modelComparisonFamily FV)) :=
  fixedModelPoint (fixed.comp (modelCoreJointComparison H))

/-- The fixed-point context square is the canonical const-composition comparison. -/
private def imageFixedJointSquare (H : FamilyComparison FV FU)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B))
      (modelComparisonFamily FV)) (a : B) :
    (fixedModelPoint fixed).app a ⋙ (modelCoreJointComparison H).app a ≅
      (FamilyComparison.identity (terminalGroupoidFamily (B := B))).app a ⋙
        (imageFixedJoint H fixed).app a :=
  Functor.constComp (Discrete PUnit.{1})
      ((fixed.app a).obj ⟨PUnit.unit⟩) ((modelCoreJointComparison H).app a) ≪≫
    (Functor.leftUnitor _).symm

-- This is exactly rightSquare of the generic draft after substitution:
-- β = fixedModelPoint fixed; β' = imageFixedJoint H fixed;
-- R = FamilyComparison.identity terminal; N = modelCoreJointComparison H.
-- Its pointwise scalar equation (no helper-definition padding):
/-- The original fixed-family naturality produces its context/coefficient square. -/
private theorem imageFixedJointSquare_coherence
    (H : FamilyComparison FV FU)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := B))
      (modelComparisonFamily FV)) {a b : B} (f : a ⟶ b)
    (x : Discrete PUnit.{1}) :
    ((modelCoreJointComparison H).app b).map
        (((fixedModelPoint fixed).naturality f).inv.app x) ≫
      (imageFixedJointSquare H fixed b).hom.app
        (((terminalGroupoidFamily (B := B)).map f.toLoc).toFunctor.obj x) ≫
      ((imageFixedJoint H fixed).app b).map
        (((FamilyComparison.identity (terminalGroupoidFamily (B := B))).naturality f).hom.app x) =
    ((modelCoreJointComparison H).naturality f).hom.app
        (((fixedModelPoint fixed).app a).obj x) ≫
      ((modelComparisonFamily FU).map f.toLoc).toFunctor.map
        ((imageFixedJointSquare H fixed a).hom.app x) ≫
      ((imageFixedJoint H fixed).naturality f).inv.app
        (((FamilyComparison.identity (terminalGroupoidFamily (B := B))).app a).obj x) := by
  rcases x with ⟨⟨⟩⟩
  simp [imageFixedJointSquare, imageFixedJoint, fixedModelPoint,
    FamilyComparison.comp, FamilyComparison.identity,
    Functor.constComp]
end JointModelCore


section JointConstructorReadouts
variable {C : Type c} [Category.{hc} C] {D : Type c₃} [Category.{h₃} D]

/-- Projecting an identity record retains the identity on its original base. -/
private theorem originalRecordIdentity_base
    (J : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j}) (x : Records J) :
    (𝟙 x : x ⟶ x).iso.hom.base = 𝟙 x.of.base := rfl

/-- Source projection and the actual arrow functor agree on each complete comparison. -/
private theorem mapChangesSource_map (F : C ⥤ D) {x y : ChangeGroupoid C} (γ : x ⟶ y) :
    (Arrow.leftFunc.core : ChangeGroupoid D ⥤ ModelGroupoid D).map ((mapChanges F).map γ) =
      F.core.map ((Arrow.leftFunc.core : ChangeGroupoid C ⥤ ModelGroupoid C).map γ) := rfl

/-- Target projection and the actual arrow functor agree on each complete comparison. -/
private theorem mapChangesTarget_map (F : C ⥤ D) {x y : ChangeGroupoid C} (γ : x ⟶ y) :
    (Arrow.rightFunc.core : ChangeGroupoid D ⥤ ModelGroupoid D).map ((mapChanges F).map γ) =
      F.core.map ((Arrow.rightFunc.core : ChangeGroupoid C ⥤ ModelGroupoid C).map γ) := rfl
end JointConstructorReadouts

section JointNativeProjectionReadouts
variable {B : Type b} [Category.{hb} B]
  {FV FU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (native : FamilyComparison FV FU)

/-- The actual change comparison applies precisely the original native functor at each coefficient. -/
private theorem changeComparison_map (a : B) {x y : (changeFamily FV).obj ⟨a⟩} (γ : x ⟶ y) :
    ((comparisonOnChanges native).app a).map γ = (mapChanges (native.app a)).map γ := rfl

/-- The actual coefficient transport uses the same map on complete semantic changes. -/
private theorem coefficientChange_map {a b : B} (f : a ⟶ b)
    {x y : (changeFamily FV).obj ⟨a⟩} (γ : x ⟶ y) :
    ((changeFamily FV).map f.toLoc).toFunctor.map γ =
      (mapChanges (FV.map f.toLoc).toFunctor).map γ := rfl

/-- The same native interchange is recovered on the source of the complete change comparison. -/
private theorem changeComparison_source_hom {a b : B} (f : a ⟶ b)
    (x : (changeFamily FV).obj ⟨a⟩) :
    ((Arrow.leftFunc.core : ChangeGroupoid (FU.obj ⟨b⟩) ⥤ ModelGroupoid (FU.obj ⟨b⟩)).map
      (((comparisonOnChanges native).naturality f).hom.app x)).iso.hom =
      (native.naturality f).hom.app x.of.left := by
  simp only [Arrow.leftFunc, Comma.fst, changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α,
    Cat.Hom.id_toFunctor, mapChangesIso, Functor.mapArrowFunctor_obj, mapChangesId, Functor.id_obj, Functor.core_obj_of,
    Functor.mapArrow_obj, Functor.id_map, Arrow.mk_left, Arrow.mk_right, Quiver.Hom.comp_toLoc,
    Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, mapChangesComp, Functor.comp_obj, Functor.comp_map,
    Arrow.mk_hom, LocallyDiscrete.mkPseudofunctor_obj, LocallyDiscrete.mkPseudofunctor_map, comparisonOnChanges,
    Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, Functor.map_comp,
    coreCategory_comp_iso, Functor.core_map_iso_hom, Core.isoMk_inv_iso, Arrow.isoMk_inv_left, Iso.refl_inv,
    Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapArrowFunctor_map_app_left,
    Core.isoMk_hom_iso, Arrow.isoMk_hom_left, Iso.refl_hom, Category.comp_id]
  change 𝟙 _ ≫ (native.naturality f).hom.app x.of.left =
    (native.naturality f).hom.app x.of.left
  exact @Category.id_comp (FU.obj ⟨b⟩) (Cat.str (FU.obj ⟨b⟩)) _ _
    ((native.naturality f).hom.app x.of.left)

/-- The same native interchange is recovered on the target of the complete change comparison. -/
private theorem changeComparison_target_hom {a b : B} (f : a ⟶ b)
    (x : (changeFamily FV).obj ⟨a⟩) :
    ((Arrow.rightFunc.core : ChangeGroupoid (FU.obj ⟨b⟩) ⥤ ModelGroupoid (FU.obj ⟨b⟩)).map
      (((comparisonOnChanges native).naturality f).hom.app x)).iso.hom =
      (native.naturality f).hom.app x.of.right := by
  simp only [Arrow.rightFunc, Comma.snd, changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α,
    Cat.Hom.id_toFunctor, mapChangesIso, Functor.mapArrowFunctor_obj, mapChangesId, Functor.id_obj, Functor.core_obj_of,
    Functor.mapArrow_obj, Functor.id_map, Arrow.mk_left, Arrow.mk_right, Quiver.Hom.comp_toLoc,
    Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, mapChangesComp, Functor.comp_obj, Functor.comp_map,
    Arrow.mk_hom, LocallyDiscrete.mkPseudofunctor_obj, LocallyDiscrete.mkPseudofunctor_map, comparisonOnChanges,
    Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, Functor.map_comp,
    coreCategory_comp_iso, Functor.core_map_iso_hom, Core.isoMk_inv_iso, Arrow.isoMk_inv_right, Iso.refl_inv,
    Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapArrowFunctor_map_app_right,
    Core.isoMk_hom_iso, Arrow.isoMk_hom_right, Iso.refl_hom, Category.comp_id]
  change 𝟙 _ ≫ (native.naturality f).hom.app x.of.right =
    (native.naturality f).hom.app x.of.right
  exact @Category.id_comp (FU.obj ⟨b⟩) (Cat.str (FU.obj ⟨b⟩)) _ _
    ((native.naturality f).hom.app x.of.right)
end JointNativeProjectionReadouts

section JointOwnedCategoryIdentities

/-- The identity law is read in the exact bundled model category. -/
private theorem ownedModelIdentity_left (M : Cat.{h₀,c₀}) {x y : M} (γ : x ⟶ y) :
    𝟙 x ≫ γ = γ := @Category.id_comp M M.str x y γ

/-- The ending identity is read in the exact bundled model category. -/
private theorem ownedModelIdentity_right (M : Cat.{h₀,c₀}) {x y : M} (γ : x ⟶ y) :
    γ ≫ 𝟙 y = γ := @Category.comp_id M M.str x y γ

/-- Mapping the identity uses the native source and target category structures. -/
private theorem ownedModelFunctor_identity (M : Cat.{h₀,c₀}) (N : Cat.{h₁,c₁})
    (F : M ⥤ N) (x : M) : F.map (𝟙 x) = 𝟙 (F.obj x) := F.map_id x
end JointOwnedCategoryIdentities

section JointEqualityProjectionReadouts
variable {C : Type c} [Category.{hc} C]

/-- Equality transport of a complete change projects to equality transport at its source. -/
private theorem originalChangeEqToHom_source {x y : ChangeGroupoid C} (same : x = y) :
    (eqToHom same).iso.hom.left = eqToHom (congrArg (fun z : ChangeGroupoid C => z.of.left) same) := by
  cases same
  rfl

/-- Equality transport of a complete change projects to equality transport at its target. -/
private theorem originalChangeEqToHom_target {x y : ChangeGroupoid C} (same : x = y) :
    (eqToHom same).iso.hom.right = eqToHom (congrArg (fun z : ChangeGroupoid C => z.of.right) same) := by
  cases same
  rfl
end JointEqualityProjectionReadouts

section JointNativeFieldReadouts
variable {B : Type b} [Category.{hb} B]
  {FV FU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (native : FamilyComparison FV FU)

/-- The underlying source field of the complete generated comparison is the same native interchange. -/
private theorem changeComparison_source_field {a b : B} (f : a ⟶ b)
    (x : (changeFamily FV).obj ⟨a⟩) :
    (((comparisonOnChanges native).naturality f).hom.app x).iso.hom.left =
      (native.naturality f).hom.app x.of.left :=
  changeComparison_source_hom native f x

/-- The underlying target field of the complete generated comparison is the same native interchange. -/
private theorem changeComparison_target_field {a b : B} (f : a ⟶ b)
    (x : (changeFamily FV).obj ⟨a⟩) :
    (((comparisonOnChanges native).naturality f).hom.app x).iso.hom.right =
      (native.naturality f).hom.app x.of.right :=
  changeComparison_target_hom native f x
end JointNativeFieldReadouts

section JointEndpointNaturalityReadout
variable {B : Type b} [Category.{hb} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  {R : Pseudofunctor (LocallyDiscrete B) Cat.{hj,j}}
  (Φ : FamilyComparison R (changeFamily F))

/-- Composing the original readout with the source endpoint retains its original inverse comparison. -/
private theorem originalEndpointSource_inv {a b : B} (f : a ⟶ b) (x : R.obj ⟨a⟩) :
    (((Φ.comp (EndpointChoice.source.family F)).naturality f).inv.app x) =
      (EndpointChoice.source.functor (F.obj ⟨b⟩)).map ((Φ.naturality f).inv.app x) := by
  change 𝟙 _ ≫ _ = _
  exact @Category.id_comp ((modelComparisonFamily F).obj ⟨b⟩)
    (Cat.str ((modelComparisonFamily F).obj ⟨b⟩)) _ _ _

/-- Composing the original readout with the target endpoint retains the same inverse comparison. -/
private theorem originalEndpointTarget_inv {a b : B} (f : a ⟶ b) (x : R.obj ⟨a⟩) :
    (((Φ.comp (EndpointChoice.target.family F)).naturality f).inv.app x) =
      (EndpointChoice.target.functor (F.obj ⟨b⟩)).map ((Φ.naturality f).inv.app x) := by
  change 𝟙 _ ≫ _ = _
  exact @Category.id_comp ((modelComparisonFamily F).obj ⟨b⟩)
    (Cat.str ((modelComparisonFamily F).obj ⟨b⟩)) _ _ _
/-- Source composition reads the same original endpoint object. -/
private theorem originalEndpointSource_obj (a : B) (x : R.obj ⟨a⟩) :
    (((Φ.comp (EndpointChoice.source.family F)).app a).obj x).of =
      ((Φ.app a).obj x).of.left := rfl

/-- Target composition reads the same original endpoint object. -/
private theorem originalEndpointTarget_obj (a : B) (x : R.obj ⟨a⟩) :
    (((Φ.comp (EndpointChoice.target.family F)).app a).obj x).of =
      ((Φ.app a).obj x).of.right := rfl

/-- The same original record arrow projects through the source endpoint after composition. -/
private theorem originalEndpointSource_map (a : B) {x y : R.obj ⟨a⟩} (γ : x ⟶ y) :
    (((Φ.comp (EndpointChoice.source.family F)).app a).map γ).iso.hom =
      ((Φ.app a).map γ).iso.hom.left := rfl

/-- The same original record arrow projects through the target endpoint after composition. -/
private theorem originalEndpointTarget_map (a : B) {x y : R.obj ⟨a⟩} (γ : x ⟶ y) :
    (((Φ.comp (EndpointChoice.target.family F)).app a).map γ).iso.hom =
      ((Φ.app a).map γ).iso.hom.right := rfl

end JointEndpointNaturalityReadout

section JointRawRecordFace

variable {B : Type b} [Category.{hb} B]
  {GV GU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison GV GU)
  (DV : ParameterData.{c,hc,j,hj,b,hb} GV)
  (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
  (parameters : ∀ a, DV.decoration a ⟶
    (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
  (witness : OriginalContextWitness H DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (extraV : ∀ a, Records (DV.decoration a) → Prop)
  (extraU : ∀ a, Records (DU.decoration a) → Prop)
  (keepV : ∀ {a b : B} (f : a ⟶ b) x, extraV a x →
    extraV b ((recordMap (GV.map f.toLoc).toFunctor
      (DV.decoration a) (DV.decoration b) (DV.map f)).obj x))
  (keepU : ∀ {a b : B} (f : a ⟶ b) x, extraU a x →
    extraU b ((recordMap (GU.map f.toLoc).toFunctor
      (DU.decoration a) (DU.decoration b) (DU.map f)).obj x))
  (keepContext : ∀ a x, extraV a x → extraU a
    ((recordMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a)).obj x))

-- These are local abbreviations of EXISTING data, not new API or fields.
/-- The identity in the generated record fiber projects to the identity of the same original base. -/
private theorem generatedRecordIdentity_base (a : B)
    (x : (recordFamily DV coherentV).obj ⟨a⟩) :
    (𝟙 x : x ⟶ x).iso.hom.base = 𝟙 x.of.base := rfl

/-- Derive the SAME raw record six-face equation from the already exposed
17 app/full-gamma/readout laws. No resulting pullback coherence is supplied.
The caller supplies appLaw/readoutLaw from the actual public *AdmittedJoint*
readouts and gammaLaw via heq_of_eq of its public comparison readout. -/
private theorem originalRawRecordSixFace
    (K : FamilyComparison (admittedFamily DV coherentV extraV keepV) (admittedFamily DU coherentU extraU keepU))
    (appLaw : ∀ a, K.app a = admittedMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a) (extraV a) (extraU a) (keepContext a))
    (gammaLaw : ∀ {a b : B} (f : a ⟶ b) (x : (admittedFamily DV coherentV extraV keepV).obj ⟨a⟩),
      HEq
        ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration b))
          from extraU b)).map ((K.naturality f).hom.app x))
        ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x.obj))
    (readoutLaw : ∀ a, K.app a ⋙ (admittedReadout DU coherentU extraU keepU).app a = (admittedReadout DV coherentV extraV keepV).app a ⋙ H.app a)
    {a b : B} (f : a ⟶ b) (x : (admittedFamily DV coherentV extraV keepV).obj ⟨a⟩) :
    (H.app b).map (((admittedReadout DV coherentV extraV keepV).naturality f).inv.app x) ≫
        (eqToIso ((readoutLaw b).symm)).hom.app
          (((admittedFamily DV coherentV extraV keepV).map f.toLoc).toFunctor.obj x) ≫
        ((admittedReadout DU coherentU extraU keepU).app b).map ((K.naturality f).hom.app x) =
      (H.naturality f).hom.app (((admittedReadout DV coherentV extraV keepV).app a).obj x) ≫
        (GU.map f.toLoc).toFunctor.map
          ((eqToIso ((readoutLaw a).symm)).hom.app x) ≫
        ((admittedReadout DU coherentU extraU keepU).naturality f).inv.app ((K.app a).obj x) := by
  -- Destructure FIRST. Merely rewriting a projected app equality in an
  -- arbitrary dependent K does not necessarily align gammaLaw's endpoints.
  rcases K with ⟨app, nat, unit, composition⟩
  have hApp : app = (fun a => admittedMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a) (extraV a) (extraU a) (keepContext a)) := funext appLaw
  subst app
  -- app is now canonical on all objects/maps, while nat is still the actual
  -- original gamma comparison. Thus HEq is converted only AFTER alignment.
  have wholeGamma := eq_of_heq (gammaLaw f x)
  have baseGamma := congrArg (fun γ => γ.iso.hom.base) wholeGamma
  have sameNative := baseGamma.trans
    (originalContextSquare_base H DV DU parameters witness fiberNatural f x.obj)
  -- Source of all padding reductions:
  -- admittedReadout = forgetLaws.comp familyReadout;
  -- ObjectProperty.ι.naturality = Iso.refl (mathlib ObjectProperty L137–139);
  -- familyReadout.naturality = eqToIso(recordMap_projection);
  -- canonical app gives exactly admittedMap_projection (body rfl).
  -- These canonical eqToIso transports are retained until this reduction.
  have projected :
      (projection (DU.decoration b)).map ((nat f).hom.app x).hom =
        (H.naturality f).hom.app ((projection (DV.decoration a)).obj x.obj) := sameNative
  let sourceBase :=
    (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x.obj).of.base
  let targetBase :=
    (((recordFamily DU coherentU).map f.toLoc).toFunctor.obj
      ((admittedMap (H.app a) (DV.decoration a) (DU.decoration a)
        (parameters a) (extraV a) (extraU a) (keepContext a)).obj x).obj).of.base
  have padded :
      (H.app b).map (𝟙 sourceBase) ≫
          (projection (DU.decoration b)).map ((nat f).hom.app x).hom =
        (H.naturality f).hom.app ((projection (DV.decoration a)).obj x.obj) ≫
          𝟙 targetBase := by
    calc
      _ = 𝟙 _ ≫ (projection (DU.decoration b)).map ((nat f).hom.app x).hom :=
        congrArg (fun q => q ≫
          (projection (DU.decoration b)).map ((nat f).hom.app x).hom)
          (@CategoryTheory.Functor.map_id (GV.obj ⟨b⟩) (Cat.str (GV.obj ⟨b⟩))
            (GU.obj ⟨b⟩) (Cat.str (GU.obj ⟨b⟩)) (H.app b) sourceBase)
      _ = (projection (DU.decoration b)).map ((nat f).hom.app x).hom :=
        @Category.id_comp (GU.obj ⟨b⟩) (Cat.str (GU.obj ⟨b⟩)) _ _ _
      _ = (H.naturality f).hom.app ((projection (DV.decoration a)).obj x.obj) := projected
      _ = _ := (@Category.comp_id (GU.obj ⟨b⟩) (Cat.str (GU.obj ⟨b⟩)) _ _ _).symm
  simp [admittedReadout, FamilyComparison.comp,
    PrimitiveCoefficientReadoutTransport.forgetLaws,
    FamilyComparison.ofStrong, familyReadout, projection,
    generatedRecordIdentity_base, Category.id_comp, Category.comp_id]
  exact padded

end JointRawRecordFace


section JointOriginalEndpoint
variable {B : Type b} [Category.{hb} B]
  {FV FU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (native : FamilyComparison FV FU)
  (DV : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FV))
  (DU : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FU))
  (parameters : ∀ a, DV.decoration a ⟶
    ((comparisonOnChanges native).app a).op.toPseudoFunctor.comp (DU.decoration a))
  (witness : OriginalContextWitness (comparisonOnChanges native) DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges native) DV DU parameters witness)
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (extraV : ∀ a, Records (DV.decoration a) → Prop)
  (extraU : ∀ a, Records (DU.decoration a) → Prop)
  (keepV : ∀ {a b : B} (f : a ⟶ b) x, extraV a x →
    extraV b ((recordMap ((changeFamily FV).map f.toLoc).toFunctor
      (DV.decoration a) (DV.decoration b) (DV.map f)).obj x))
  (keepU : ∀ {a b : B} (f : a ⟶ b) x, extraU a x →
    extraU b ((recordMap ((changeFamily FU).map f.toLoc).toFunctor
      (DU.decoration a) (DU.decoration b) (DU.map f)).obj x))
  (keepContext : ∀ a x, extraV a x → extraU a
    ((recordMap ((comparisonOnChanges native).app a) (DV.decoration a) (DU.decoration a) (parameters a)).obj x))


variable
  (K : FamilyComparison (admittedFamily DV coherentV extraV keepV) (admittedFamily DU coherentU extraU keepU))
  (appLaw : ∀ a, K.app a = admittedMap ((comparisonOnChanges native).app a) (DV.decoration a) (DU.decoration a) (parameters a) (extraV a) (extraU a) (keepContext a))
  (gammaLaw : ∀ {a b : B} (f : a ⟶ b) (x : (admittedFamily DV coherentV extraV keepV).obj ⟨a⟩),
    HEq ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration b))
      from extraU b)).map ((K.naturality f).hom.app x))
      ((originalContextSquare (comparisonOnChanges native) DV DU parameters
        witness fiberNatural f).inv.app x.obj))
  (readoutLaw : ∀ a, K.app a ⋙ (admittedReadout DU coherentU extraU keepU).app a =
    (admittedReadout DV coherentV extraV keepV).app a ⋙ (comparisonOnChanges native).app a)
  (side : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily FV))

include parameters witness fiberNatural keepContext appLaw gammaLaw in
/-- The original full-gamma readout yields the endpoint modification square; no resulting pullback coherence is prescribed. -/
private theorem originalEndpointJoint_leftSquare {a b : B} (f : a ⟶ b) :
    ((coefficientPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed) f).comp
      (contextPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed)
        ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed)
        K (FamilyComparison.identity _) (modelCoreJointComparison native)
        (fun a => originalEndpointReadoutIso (native.app a) ((admittedReadout DV coherentV extraV keepV).app a) ((admittedReadout DU coherentU extraU keepU).app a)
          (K.app a) (readoutLaw a) side) (imageFixedJointSquare native fixed) b)).squareLeft.iso.hom ≫
        Functor.whiskerRight (K.naturality f).hom (((admittedReadout DU coherentU extraU keepU).comp (side.family FU)).app b) =
      Functor.whiskerLeft (((admittedReadout DV coherentV extraV keepV).comp (side.family FV)).app a)
          ((modelCoreJointComparison native).naturality f).hom ≫
        ((contextPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed)
          ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed)
          K (FamilyComparison.identity _) (modelCoreJointComparison native)
          (fun a => originalEndpointReadoutIso (native.app a) ((admittedReadout DV coherentV extraV keepV).app a) ((admittedReadout DU coherentU extraU keepU).app a)
            (K.app a) (readoutLaw a) side) (imageFixedJointSquare native fixed) a).comp
          (coefficientPullbackCospan ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed) f)).squareLeft.iso.hom := by
  apply NatTrans.ext
  funext x
  have raw := originalRawRecordSixFace (comparisonOnChanges native) DV DU parameters
    witness fiberNatural coherentV coherentU extraV extraU keepV keepU keepContext
    K appLaw gammaLaw readoutLaw f x
  have image := congrArg ((side.functor (FU.obj ⟨b⟩)).map) raw
  have lowered := congrArg (fun γ => γ.iso.hom) image
  cases side <;>
    simp only [coefficientPullbackCospan, contextPullbackCospan,
      CatCospanTransform.comp, CatCommSq.vComp_iso_hom_app,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.symm_hom,
      originalEndpointSource_inv, originalEndpointTarget_inv,
      originalEndpointReadoutIso_source_hom, originalEndpointReadoutIso_target_hom]
  all_goals
    apply Core.hom_ext
    simpa only [coreCategory_comp_iso, Iso.trans_hom,
      modelComparisonFamily_comp_hom,
      originalEndpointSource_map, originalEndpointTarget_map,
      originalEndpointSource_obj, originalEndpointTarget_obj,
      modelCoreJointComparison_map_hom, modelComparisonFamily_map_hom,
      modelCoreJointComparison_naturality,
      Functor.core_map_iso_hom,
      CategoryTheory.Functor.map_comp,
      changeComparison_source_hom, changeComparison_target_hom,
      changeComparison_source_field, changeComparison_target_field,
      changeComparison_map, coefficientChange_map,
      EndpointChoice.functor, source, target,
      Arrow.leftFunc, Arrow.rightFunc, Comma.fst, Comma.snd,
      mapChanges, Functor.mapArrow,
      Category.assoc]
      using lowered


/-- The specified fixed family supplies the right endpoint modification square. -/
private theorem originalEndpointJoint_rightSquare {a b : B} (f : a ⟶ b) :
    ((coefficientPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed) f).comp
      (contextPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed)
        ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed)
        K (FamilyComparison.identity _) (modelCoreJointComparison native)
        (fun a => originalEndpointReadoutIso (native.app a) ((admittedReadout DV coherentV extraV keepV).app a) ((admittedReadout DU coherentU extraU keepU).app a)
          (K.app a) (readoutLaw a) side) (imageFixedJointSquare native fixed) b)).squareRight.iso.hom ≫
        Functor.whiskerRight ((FamilyComparison.identity (terminalGroupoidFamily (B := B))).naturality f).hom
          ((imageFixedJoint native fixed).app b) =
      Functor.whiskerLeft ((fixedModelPoint fixed).app a)
          ((modelCoreJointComparison native).naturality f).hom ≫
        ((contextPullbackCospan ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed)
          ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed)
          K (FamilyComparison.identity _) (modelCoreJointComparison native)
          (fun a => originalEndpointReadoutIso (native.app a) ((admittedReadout DV coherentV extraV keepV).app a) ((admittedReadout DU coherentU extraU keepU).app a)
            (K.app a) (readoutLaw a) side) (imageFixedJointSquare native fixed) a).comp
          (coefficientPullbackCospan ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed) f)).squareRight.iso.hom := by
  apply NatTrans.ext
  funext x
  let lead := ((modelCoreJointComparison native).app b).map
    (((fixedModelPoint fixed).naturality f).inv.app x)
  let tail := (imageFixedJointSquare native fixed b).hom.app
    (((terminalGroupoidFamily (B := B)).map f.toLoc).toFunctor.obj x)
  have point := imageFixedJointSquare_coherence native fixed f x
  change lead ≫ tail ≫ 𝟙 _ = _ at point
  have drop : lead ≫ tail ≫ 𝟙 _ = lead ≫ tail :=
    (Category.assoc lead tail (𝟙 _)).symm.trans
      (@Category.comp_id (ModelGroupoid (FU.obj ⟨b⟩)) inferInstance _ _ (lead ≫ tail))
  have clean := drop.symm.trans point
  simpa [lead, tail, coefficientPullbackCospan, contextPullbackCospan, CatCospanTransform.comp,
    CatCommSq.vComp, Category.assoc] using clean

/-- The same generated original records form the endpoint comparison over the entire coefficient base. -/
private def originalNativeEndpointFamilyComparison :=
  originalPullbackFamilyComparison
    ((admittedReadout DV coherentV extraV keepV).comp (side.family FV)) (fixedModelPoint fixed)
    ((admittedReadout DU coherentU extraU keepU).comp (side.family FU)) (imageFixedJoint native fixed)
    K (FamilyComparison.identity _) (modelCoreJointComparison native)
    (fun a => originalEndpointReadoutIso (native.app a) ((admittedReadout DV coherentV extraV keepV).app a) ((admittedReadout DU coherentU extraU keepU).app a)
      (K.app a) (readoutLaw a) side) (imageFixedJointSquare native fixed)
    (fun f => originalEndpointJoint_leftSquare (native := native) (DV := DV) (DU := DU)
      (parameters := parameters) (witness := witness) (fiberNatural := fiberNatural)
      (coherentV := coherentV) (coherentU := coherentU) (extraV := extraV) (extraU := extraU)
      (keepV := keepV) (keepU := keepU) (keepContext := keepContext) (K := K)
      (appLaw := appLaw) (gammaLaw := gammaLaw) (readoutLaw := readoutLaw)
      (side := side) (fixed := fixed) f)
    (fun f => originalEndpointJoint_rightSquare (native := native) (DV := DV) (DU := DU)
      (coherentV := coherentV) (coherentU := coherentU) (extraV := extraV) (extraU := extraU)
      (keepV := keepV) (keepU := keepU) (K := K) (readoutLaw := readoutLaw)
      (side := side) (fixed := fixed) f)
end JointOriginalEndpoint

section JointGeneralSelectors
variable {B : Type b} [Category.{hb} B]

/-- A natural map of independently sized value sets generates its discrete-family comparison. -/
private def discreteJointMap {E : B ⥤ Type c₀} {E' : B ⥤ Type c₁}
    (values : ∀ a, E.obj a → E'.obj a)
    (natural : ∀ {a b : B} (f : a ⟶ b) x, values b (E.map f x) = E'.map f (values a x)) :
    FamilyComparison (discreteValueFamily E) (discreteValueFamily E') where
  app a := Discrete.functor (fun x => Discrete.mk (values a x))
  naturality f := Discrete.natIso (fun x => eqToIso (Discrete.ext (natural f x.as)))
  unit := by
    intro a x
    change (_ : (_ : Discrete (E'.obj a)) ⟶ (_ : Discrete (E'.obj a))) = _
    exact Subsingleton.elim _ _
  composition := by
    intro a b c f g x
    change (_ : (_ : Discrete (E'.obj c)) ⟶ (_ : Discrete (E'.obj c))) = _
    exact Subsingleton.elim _ _

variable {PV : Pseudofunctor (LocallyDiscrete B) Cat.{h₀,c₀}}
  {PU : Pseudofunctor (LocallyDiscrete B) Cat.{h₁,c₁}}
  (endpoint : FamilyComparison PV PU)
  (EV : B ⥤ Type c₂) (EU : B ⥤ Type c₃)
  (WV : B ⥤ Type c₄) (WU : B ⥤ Type c₅)
  (evaluationV : FamilyComparison PV (discreteValueFamily EV))
  (evaluationU : FamilyComparison PU (discreteValueFamily EU))
  (values : ∀ a, EV.obj a → EU.obj a)
  (valuesNatural : ∀ {a b : B} (f : a ⟶ b) x, values b (EV.map f x) = EU.map f (values a x))
  (witnesses : ∀ a, WV.obj a → WU.obj a)
  (witnessesNatural : ∀ {a b : B} (f : a ⟶ b) x, witnesses b (WV.map f x) = WU.map f (witnesses a x))
  (selectV : ∀ a, WV.obj a → EV.obj a)
  (selectVNatural : ∀ {a b : B} (f : a ⟶ b) x, selectV b (WV.map f x) = EV.map f (selectV a x))
  (selectU : ∀ a, WU.obj a → EU.obj a)
  (selectUNatural : ∀ {a b : B} (f : a ⟶ b) x, selectU b (WU.map f x) = EU.map f (selectU a x))
  (evaluationSquare : ∀ a, evaluationV.app a ⋙ (discreteJointMap values valuesNatural).app a ≅
    endpoint.app a ⋙ evaluationU.app a)
  (selectionSquare : ∀ a, (discreteJointMap selectV selectVNatural).app a ⋙
    (discreteJointMap values valuesNatural).app a ≅
      (discreteJointMap witnesses witnessesNatural).app a ⋙ (discreteJointMap selectU selectUNatural).app a)

/-- Both genuine pullbacks retain every original evaluation and selector witness over the same endpoint comparison. -/
private def originalConditionalFamilyComparison :=
  originalPullbackFamilyComparison
    evaluationV (discreteJointMap selectV selectVNatural)
    evaluationU (discreteJointMap selectU selectUNatural)
    endpoint (discreteJointMap witnesses witnessesNatural) (discreteJointMap values valuesNatural)
    evaluationSquare selectionSquare
    (by
      intro a b f
      apply NatTrans.ext
      funext x
      change (_ : (_ : Discrete (EU.obj b)) ⟶ (_ : Discrete (EU.obj b))) = _
      exact Subsingleton.elim _ _)
    (by
      intro a b f
      apply NatTrans.ext
      funext x
      change (_ : (_ : Discrete (EU.obj b)) ⟶ (_ : Discrete (EU.obj b))) = _
      exact Subsingleton.elim _ _)

/-- Existing fiber equivalences evaluate, apply the same actual conditional comparison, and restore the target presentation. -/
private def originalConditionalStrictPair
    (SV : B → Cat.{hv,sv}) (SU : B → Cat.{hu,su})
    (presentV : ∀ a, SV a ≌ PV.obj ⟨a⟩) (presentU : ∀ a, SU a ≌ PU.obj ⟨a⟩) :=
  let conditional := originalConditionalFamilyComparison endpoint EV EU WV WU evaluationV evaluationU
    values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
    evaluationSquare selectionSquare
  let strictV a := Cat.of (CategoricalPullback ((presentV a).functor ⋙ evaluationV.app a)
    ((discreteJointMap selectV selectVNatural).app a))
  let strictU a := Cat.of (CategoricalPullback ((presentU a).functor ⋙ evaluationU.app a)
    ((discreteJointMap selectU selectUNatural).app a))
  let conditionalV := twoPullbackFamily PV (discreteValueFamily WV) (discreteValueFamily EV)
    evaluationV (discreteJointMap selectV selectVNatural)
  let conditionalU := twoPullbackFamily PU (discreteValueFamily WU) (discreteValueFamily EU)
    evaluationU (discreteJointMap selectU selectUNatural)
  let eV (a : B) : strictV a ≌ conditionalV.obj ⟨a⟩ :=
    jointEvaluatedPresentation (presentV a) (evaluationV.app a)
      ((discreteJointMap selectV selectVNatural).app a)
  let eU (a : B) : strictU a ≌ conditionalU.obj ⟨a⟩ :=
    jointEvaluatedPresentation (presentU a) (evaluationU.app a)
      ((discreteJointMap selectU selectUNatural).app a)
  (conditional,
    ((equivalentFiberEvaluation conditionalV strictV eV).comp conditional).comp
      (equivalentFiberRestoration conditionalU strictU eU))
end JointGeneralSelectors


/-- The original admitted comparison category inherits its full ambient groupoid, with only the supplied extra-rule closure. -/
local instance originalJointAdmittedGroupoid
    {B : Type b} [Category.{hb} B]
    {G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
    (D : ParameterData G) (coherent : ParameterCoherence D)
    (extra : ∀ a, Records (D.decoration a) → Prop)
    (keep : ∀ {a a' : B} (f : a ⟶ a') x, extra a x → extra a'
      ((recordMap (G.map f.toLoc).toFunctor (D.decoration a) (D.decoration a') (D.map f)).obj x))
    (a : B) : Groupoid ((admittedFamily D coherent extra keep).obj ⟨a⟩) :=
  inferInstanceAs (Groupoid ((show ObjectProperty (Records (D.decoration a)) from extra a).FullSubcategory))

section OriginalConditionalStrictDriver
variable {B : Type b} [Category.{hb} B]
  {FV FU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (native : FamilyComparison FV FU)
  (DV : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FV))
  (DU : ParameterData.{max c hc,hc,j,hj,b,hb} (changeFamily FU))
  (parameters : ∀ a, DV.decoration a ⟶
    ((comparisonOnChanges native).app a).op.toPseudoFunctor.comp (DU.decoration a))
  (witness : OriginalContextWitness (comparisonOnChanges native) DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges native) DV DU parameters witness)
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (extraV : ∀ a, Records (DV.decoration a) → Prop)
  (extraU : ∀ a, Records (DU.decoration a) → Prop)
  (keepV : ∀ {a b : B} (f : a ⟶ b) x, extraV a x →
    extraV b ((recordMap ((changeFamily FV).map f.toLoc).toFunctor
      (DV.decoration a) (DV.decoration b) (DV.map f)).obj x))
  (keepU : ∀ {a b : B} (f : a ⟶ b) x, extraU a x →
    extraU b ((recordMap ((changeFamily FU).map f.toLoc).toFunctor
      (DU.decoration a) (DU.decoration b) (DU.map f)).obj x))
  (keepContext : ∀ a x, extraV a x → extraU a
    ((recordMap ((comparisonOnChanges native).app a) (DV.decoration a) (DU.decoration a) (parameters a)).obj x))


variable
  (K : FamilyComparison (admittedFamily DV coherentV extraV keepV) (admittedFamily DU coherentU extraU keepU))
  (appLaw : ∀ a, K.app a = admittedMap ((comparisonOnChanges native).app a) (DV.decoration a) (DU.decoration a) (parameters a) (extraV a) (extraU a) (keepContext a))
  (gammaLaw : ∀ {a b : B} (f : a ⟶ b) (x : (admittedFamily DV coherentV extraV keepV).obj ⟨a⟩),
    HEq ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration b))
      from extraU b)).map ((K.naturality f).hom.app x))
      ((originalContextSquare (comparisonOnChanges native) DV DU parameters
        witness fiberNatural f).inv.app x.obj))
  (readoutLaw : ∀ a, K.app a ⋙ (admittedReadout DU coherentU extraU keepU).app a =
    (admittedReadout DV coherentV extraV keepV).app a ⋙ (comparisonOnChanges native).app a)
  (side : EndpointChoice)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily FV))


/-- Lift the same original native/decorated comparison through both genuine pullbacks and the existing two-stage presentation, retaining arbitrary selector witnesses. -/
def originalConditionalStrictTransport :=
  let endpoint := originalNativeEndpointFamilyComparison (native := native) (DV := DV) (DU := DU)
    (parameters := parameters) (witness := witness) (fiberNatural := fiberNatural)
    (coherentV := coherentV) (coherentU := coherentU) (extraV := extraV) (extraU := extraU)
    (keepV := keepV) (keepU := keepU) (keepContext := keepContext) (K := K)
    (appLaw := appLaw) (gammaLaw := gammaLaw) (readoutLaw := readoutLaw) (side := side) (fixed := fixed)
  let endpointV := endpointChangeFamily (admittedFamily DV coherentV extraV keepV)
    (modelComparisonFamily FV) ((admittedReadout DV coherentV extraV keepV).comp (side.family FV))
    (fixedModelPoint fixed)
  let endpointU := endpointChangeFamily (admittedFamily DU coherentU extraU keepU)
    (modelComparisonFamily FU) ((admittedReadout DU coherentU extraU keepU).comp (side.family FU))
    (imageFixedJoint native fixed)
  let SV a := Cat.of (StrictEndpointFiber
    (CategoricalPullback.π₂ (((admittedReadout DV coherentV extraV keepV).app a)) (𝟭 _) ⋙ side.functor (FV.obj ⟨a⟩))
      ((fixed.app a).obj ⟨PUnit.unit⟩))
  let SU a := Cat.of (StrictEndpointFiber
    (CategoricalPullback.π₂ (((admittedReadout DU coherentU extraU keepU).app a)) (𝟭 _) ⋙ side.functor (FU.obj ⟨a⟩))
      ((native.app a).core.obj ((fixed.app a).obj ⟨PUnit.unit⟩)))
  let presentV a := strictEndpointPresentation ((admittedReadout DV coherentV extraV keepV).app a) side ((fixed.app a).obj ⟨PUnit.unit⟩)
  let presentU a := strictEndpointPresentation ((admittedReadout DU coherentU extraU keepU).app a) side
    ((native.app a).core.obj ((fixed.app a).obj ⟨PUnit.unit⟩))
  fun (EV : B ⥤ Type c₀) (EU : B ⥤ Type c₁)
      (WV : B ⥤ Type c₂) (WU : B ⥤ Type c₃) =>
    fun evaluationV evaluationU values valuesNatural witnesses witnessesNatural
        selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare =>
      originalConditionalStrictPair (PV := endpointV) (PU := endpointU)
        endpoint EV EU WV WU evaluationV evaluationU
        values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
        evaluationSquare selectionSquare SV SU presentV presentU
end OriginalConditionalStrictDriver

/-- Reuse the domain of the next existing primitive input as a type annotation, preserving its exact original declaration and universe data. -/
private abbrev originalArgumentType {A : Sort c₄} {B : A → Sort c₅}
    (_f : (a : A) → B a) : Sort c₄ := A

section ActualOriginalSetDriver
variable {K₀ : Type d} [Category.{hd} K₀]

/-- Apply the same actual source17 factory to its original primitive/coherence prefix once, retaining its literal remaining input types. -/
private def setOriginalRecordAfterCoherence (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K₀)
    (L : Type b) [Category.{hb} L] {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (DV : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) (DU : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))))
    (parameters : ∀ a, DV.decoration a ⟶ ((comparisonOnChanges (setContextJointComparison D L inside)).app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters witness)
    (coherentV : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) DV) (coherentU : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U)))) DU)
 :=
  @setAdmittedJointComparison.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU

/-- The actual Set native rows and the source17 generated original records supply every input of the endpoint/conditional/strict construction. -/
def setOriginalConditionalStrictTransport (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K₀)
    (L : Type b) [Category.{hb} L] {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (DV : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) (DU : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))))
    (parameters : ∀ a, DV.decoration a ⟶ ((comparisonOnChanges (setContextJointComparison D L inside)).app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters witness)
    (coherentV : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) DV) (coherentU : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U)))) DU)
    (unitFiber : originalArgumentType (setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)))
    (compositionFiber : originalArgumentType (setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU) unitFiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : L} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap ((changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V))).map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : L} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap ((changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))).map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a ((recordMap ((comparisonOnChanges (setContextJointComparison D L inside)).app a) (DV.decoration a) (DU.decoration a) (parameters a)).obj x))
    (side : EndpointChoice)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := L))
      (modelComparisonFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) :=
  let native := setContextJointComparison D L inside
  let records := setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU) unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext
  originalConditionalStrictTransport (native := native)
    (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural)
    (coherentV := coherentV) (coherentU := coherentU) (extraV := extraV) (extraU := extraU)
    (keepV := @keepV) (keepU := @keepU) (keepContext := keepContext) (K := records)
    (appLaw := fun a => @setAdmittedJointComparison_app.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (gammaLaw := fun {a b} f x => heq_of_eq (@setAdmittedJointComparison_comparison.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a b f x))
    (readoutLaw := fun a => @setAdmittedJointComparison_readout.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (side := side) (fixed := fixed)
end ActualOriginalSetDriver

section JointConstantNativeComparison
variable {I : Type d} [Category.{hd} I]
  {F G : TheorySemantics.{d,hd,c,hc} I}

/-- The original total lift sends a modification through the actual model-fiber inclusion on each complete total object. -/
private theorem totalJointModification_app {α β : F ⟶ G} (m : α ⟶ β)
    (x : TotalCategory F) :
    ((totalHomMap F G).map m).app x =
      (CoGrothendieck.ι G x.base).map ((m.as.app ⟨Opposite.op x.base⟩).toNatTrans.app x.fiber) := rfl

/-- The inverse of the canonical native constant-context cell is exactly the original coefficient-first unit pasting. -/
private theorem jointConstantNativeComparison_reverse (t : F ⟶ G) :
    (totalSquare t (𝟙 G) (𝟙 F) t (constantContextNativeCell t)).symm =
      Functor.isoWhiskerRight (CoGrothendieck.mapIdIso F) (CoGrothendieck.map t) ≪≫
        Functor.leftUnitor (CoGrothendieck.map t) ≪≫
        (Functor.rightUnitor (CoGrothendieck.map t)).symm ≪≫
        Functor.isoWhiskerLeft (CoGrothendieck.map t) (CoGrothendieck.mapIdIso G).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp [totalSquare, constantContextNativeCell, totalJointModification_app,
    CoGrothendieck.mapCompIso, CoGrothendieck.mapIdIso,
    Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
    Functor.comp_obj, Functor.id_obj]
  let image : TotalCategory G := (CoGrothendieck.ι G x.base).obj
    ((t.app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber)
  change (𝟙 image ≫ 𝟙 image ≫ 𝟙 image : image ⟶ image) = 𝟙 image
  exact (@Category.id_comp (TotalCategory G) (Cat.str (Cat.of (TotalCategory G)))
    image image (𝟙 image ≫ 𝟙 image)).trans
      (@Category.id_comp (TotalCategory G) (Cat.str (Cat.of (TotalCategory G)))
        image image (𝟙 image))

end JointConstantNativeComparison


section JointCanonicalUnitPasting
variable {A : Type c₀} [Category.{h₀} A] {C : Type c₁} [Category.{h₁} C]
  (F : A ⥤ A) (G : C ⥤ C) (η : F ≅ 𝟭 A) (ε : G ≅ 𝟭 C)

/-- The coefficient-first constant-context word uses the same native unit comparisons at both ends. -/
private def canonicalUnitPasting (H : A ⥤ C) : F ⋙ H ≅ H ⋙ G :=
  Functor.isoWhiskerRight η H ≪≫ Functor.leftUnitor H ≪≫
    (Functor.rightUnitor H).symm ≪≫ Functor.isoWhiskerLeft H ε.symm

/-- Retagging a whole context functor preserves the entire canonical unit word. -/
private theorem canonicalUnitPasting_transport {H H' : A ⥤ C} (same : H = H') :
    eqToIso (congrArg (fun K => F ⋙ K) same) ≪≫ canonicalUnitPasting F G η ε H' ≪≫
      (eqToIso (congrArg (fun K => K ⋙ G) same)).symm = canonicalUnitPasting F G η ε H := by
  cases same
  simp
end JointCanonicalUnitPasting

section ActualSetOriginalChi
variable {K : Type d} [Category.{hd} K]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
  {L : Type b} [Category.{hb} L] {U V : D.ClosedContextFamily}

/-- The existing whole native context readout identifies the same original Set context map, without replacing its state action. -/
private theorem setJointContextFunctor_eq (inside : U ≤ V) :
    CoGrothendieck.map (setNativeContext D inside) = D.contextModelRestriction inside :=
  eq_of_heq (setContextTotalMap D inside)

/-- Transport only the endpoints of the old Set chi along its proven whole native context equality. -/
def setOriginalContextChi (inside : U ≤ V) {a b : L} (f : a ⟶ b) :=
  let same := setJointContextFunctor_eq D inside
  eqToIso (congrArg (fun H => CoGrothendieck.map (𝟙 (D.models V).toPseudoFunctor') ⋙ H) same) ≪≫
    setContextScalarChi D inside f ≪≫
    (eqToIso (congrArg (fun H => H ⋙ CoGrothendieck.map (𝟙 (D.models U).toPseudoFunctor')) same)).symm

/-- The old coefficient-first Set chi is the inverse of the same new native context-first cell, as a whole natural isomorphism. -/
theorem setOriginalContextChi_eq_generated (inside : U ≤ V) {a b : L} (f : a ⟶ b) :
    setOriginalContextChi D inside f =
      (totalSquare (setNativeContext D inside) (𝟙 (D.models U).toPseudoFunctor')
        (𝟙 (D.models V).toPseudoFunctor') (setNativeContext D inside)
        (constantContextNativeCell (setNativeContext D inside))).symm := by
  have old := canonicalUnitPasting_transport
    (CoGrothendieck.map (𝟙 (D.models V).toPseudoFunctor'))
    (CoGrothendieck.map (𝟙 (D.models U).toPseudoFunctor'))
    (CoGrothendieck.mapIdIso _) (CoGrothendieck.mapIdIso _)
    (setJointContextFunctor_eq D inside)
  exact old.trans (jointConstantNativeComparison_reverse (setNativeContext D inside)).symm
end ActualSetOriginalChi

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
