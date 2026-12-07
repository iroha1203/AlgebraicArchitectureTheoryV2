import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # Native unit and tower comparison lemmas

These are the existing componentwise and pseudofunctor calculations on native
model rows. They preserve the actual, possibly nontrivial scalar unit and tower
isomorphisms. No category, model, coefficient action or coherence certificate is
introduced by this module.
-/

universe c hc d hd u b hb w v
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section NativeJointPreservation

open CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w,v} B]
  (L : Pseudofunctor B Cat.{hc,c})

/-- The hom component obtained by mapping a native interchange and its actual composition comparisons. -/
def mappedSquareHom {a b a' b' : B}
    (t : a ⟶ b) (q : b ⟶ b') (p : a ⟶ a') (t' : a' ⟶ b')
    (χ : t ≫ q ≅ p ≫ t') :
    (L.map t ≫ L.map q) ⟶ (L.map p ≫ L.map t') :=
  (L.mapComp t q).inv ≫ L.map₂ χ.hom ≫ (L.mapComp p t').hom

/-- The mapped native coefficient unit uses the actual, possibly nontrivial, unit isomorphism. -/
def mappedUnitHom {a : B} (p : a ⟶ a) (η : p ≅ 𝟙 a) :
    L.map p ⟶ 𝟙 (L.obj a) := L.map₂ η.hom ≫ (L.mapId a).hom

/-- The mapped coefficient tower uses the native composition isomorphism in its join direction. -/
def mappedProductHom {a b d : B}
    (p : a ⟶ b) (q : b ⟶ d) (r : a ⟶ d) (μ : p ≫ q ≅ r) :
    (L.map p ≫ L.map q) ⟶ L.map r :=
  (L.mapComp p q).inv ≫ L.map₂ μ.hom

/-- An arbitrary pseudofunctor sends the native joint unit equation to the whole mapped unit equation. -/
theorem mappedUnitSquare {a b : B}
    (t : a ⟶ b) (p : a ⟶ a) (q : b ⟶ b)
    (ηV : p ≅ 𝟙 a) (ηU : q ≅ 𝟙 b) (χ : t ≫ q ≅ p ≫ t)
    (native : χ.hom ≫ (ηV.hom ▷ t) ≫ (λ_ t).hom =
      (t ◁ ηU.hom) ≫ (ρ_ t).hom) :
    mappedSquareHom L t q p t χ ≫ (mappedUnitHom L p ηV ▷ L.map t) ≫
        (λ_ (L.map t)).hom =
      (L.map t ◁ mappedUnitHom L q ηU) ≫ (ρ_ (L.map t)).hom := by
  have mapped := congrArg
    (fun k : (t ≫ q) ⟶ t => (L.mapComp t q).inv ≫ L.map₂ k) native
  simpa only [mappedSquareHom, mappedUnitHom, L.map₂_comp,
    L.map₂_whisker_right, L.map₂_whisker_left,
    L.map₂_left_unitor, L.map₂_right_unitor,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp] using mapped

/-- The inverse associator comparison follows from the already specified pseudofunctor comparison, not strictness. -/
private theorem mappedAssociatorInv {a b d e : B}
    (f : a ⟶ b) (g : b ⟶ d) (h : d ⟶ e) :
    L.map₂ (α_ f g h).inv =
      (L.mapComp f (g ≫ h)).hom ≫
        (L.map f ◁ (L.mapComp g h).hom) ≫
        (α_ (L.map f) (L.map g) (L.map h)).inv ≫
        ((L.mapComp f g).inv ▷ L.map h) ≫
        (L.mapComp (f ≫ g) h).inv := by
  apply (cancel_mono (L.map₂ (α_ f g h).hom)).1
  rw [L.map₂_inv_hom]
  simp only [L.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]

/-- An arbitrary pseudofunctor sends the native joint tower equation to the whole mapped tower equation. -/
theorem mappedTowerSquare {a₀ a₁ a₂ b₀ b₁ b₂ : B}
    (t₀ : a₀ ⟶ b₀) (t₁ : a₁ ⟶ b₁) (t₂ : a₂ ⟶ b₂)
    (p₀ : a₀ ⟶ a₁) (p₁ : a₁ ⟶ a₂) (p₂ : a₀ ⟶ a₂)
    (q₀ : b₀ ⟶ b₁) (q₁ : b₁ ⟶ b₂) (q₂ : b₀ ⟶ b₂)
    (μV : p₀ ≫ p₁ ≅ p₂) (μU : q₀ ≫ q₁ ≅ q₂)
    (χ₀ : t₀ ≫ q₀ ≅ p₀ ≫ t₁) (χ₁ : t₁ ≫ q₁ ≅ p₁ ≫ t₂)
    (χ₂ : t₀ ≫ q₂ ≅ p₂ ≫ t₂)
    (native : (t₀ ◁ μU.hom) ≫ χ₂.hom =
      (α_ t₀ q₀ q₁).inv ≫ (χ₀.hom ▷ q₁) ≫
        (α_ p₀ t₁ q₁).hom ≫ (p₀ ◁ χ₁.hom) ≫
        (α_ p₀ p₁ t₂).inv ≫ (μV.hom ▷ t₂)) :
    (L.map t₀ ◁ mappedProductHom L q₀ q₁ q₂ μU) ≫
        mappedSquareHom L t₀ q₂ p₂ t₂ χ₂ =
      (α_ (L.map t₀) (L.map q₀) (L.map q₁)).inv ≫
        (mappedSquareHom L t₀ q₀ p₀ t₁ χ₀ ▷ L.map q₁) ≫
        (α_ (L.map p₀) (L.map t₁) (L.map q₁)).hom ≫
        (L.map p₀ ◁ mappedSquareHom L t₁ q₁ p₁ t₂ χ₁) ≫
        (α_ (L.map p₀) (L.map p₁) (L.map t₂)).inv ≫
        (mappedProductHom L p₀ p₁ p₂ μV ▷ L.map t₂) := by
  have mapped := congrArg
    (fun k : (t₀ ≫ (q₀ ≫ q₁)) ⟶ (p₂ ≫ t₂) =>
      (L.map t₀ ◁ (L.mapComp q₀ q₁).inv) ≫
        (L.mapComp t₀ (q₀ ≫ q₁)).inv ≫ L.map₂ k ≫
        (L.mapComp p₂ t₂).hom) native
  simpa only [mappedSquareHom, mappedProductHom, L.map₂_comp,
    L.map₂_whisker_left, L.map₂_whisker_right, L.map₂_associator,
    mappedAssociatorInv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight_assoc, Category.id_comp, Category.comp_id] using mapped


end NativeJointPreservation

section NativeUnitComponents
variable {I : Type d} [Category.{hd} I]
  {F G : TheorySemantics.{d,hd,c,hc} I}
  (t : F ⟶ G) (p : F ⟶ F) (q : G ⟶ G)
  (ηV : p ≅ 𝟙 F) (ηU : q ≅ 𝟙 G) (χ : t ≫ q ≅ p ≫ t)

/-- A native unit square at one original theory, with arbitrary native scalar-unit components. -/
def NativeUnitComponent (i : LocallyDiscrete Iᵒᵖ) : Prop :=
  χ.hom.as.app i ≫ (ηV.hom.as.app i ▷ t.app i) ≫ (λ_ (t.app i)).hom =
    (t.app i ◁ ηU.hom.as.app i) ≫ (ρ_ (t.app i)).hom

/-- The whole native unit equation is stated before choosing any mode or model row. -/
def NativeUnitSquare : Prop :=
  χ.hom ≫ (ηV.hom ▷ t) ≫ (λ_ t).hom =
    (t ◁ ηU.hom) ≫ (ρ_ t).hom

/-- Componentwise original unit squares generate equality of the entire native modifications. -/
theorem nativeUnitSquareOfComponents
    (point : ∀ i, NativeUnitComponent t p q ηV ηU χ i) :
    NativeUnitSquare t p q ηV ηU χ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro i
  exact point i
end NativeUnitComponents

section CatNativeUnit
variable {C D : Cat.{hc,c}}

/-- The identity-functor transport compares the actual left and right Cat unitors. -/
private theorem catUnitTransport (t : C ⟶ D) :
    eqToHom (show t ≫ 𝟙 D = 𝟙 C ≫ t by simp) ≫ (λ_ t).hom = (ρ_ t).hom := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app, eqToHom_refl,
    Category.id_comp, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
    Functor.comp_obj, Functor.id_obj]

/-- A raw UnitAt component implies the full Cat unit square without replacing either scalar unit by equality transport. -/
theorem catNativeUnitFromSquare
    (t : C ⟶ D) (p : C ⟶ C) (q : D ⟶ D)
    (ηV : p ≅ 𝟙 C) (ηU : q ≅ 𝟙 D) (square : t ≫ q = p ≫ t)
    (original : (t ◁ ηU.hom) ≫
        eqToHom (show t ≫ 𝟙 D = 𝟙 C ≫ t by simp) =
      eqToHom square ≫ (ηV.hom ▷ t)) :
    eqToHom square ≫ (ηV.hom ▷ t) ≫ (λ_ t).hom =
      (t ◁ ηU.hom) ≫ (ρ_ t).hom := by
  have joined := congrArg (fun k => k ≫ (λ_ t).hom) original.symm
  simpa only [Category.assoc, catUnitTransport] using joined

end CatNativeUnit

section AssembledUnitReadback
variable {B : Type b} [Category.{hb} B] {J : Type d} [Category.{hd} J]
  (rows : TheoryRows.{b,hb,d,hd,c,hc} B Jᵒᵖ)
  (units : ∀ R, rows.UnitNatural R)
  (compositors : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), rows.CompNatural f g)

/-- Read an assembled unit component through the existing main coefficient-unit readout, without expanding any model. -/
theorem assembledUnitHom (R : B) (i : LocallyDiscrete Jᵒᵖ) :
    ((rows.assemble units compositors).mapId ⟨R⟩).hom.as.app i =
      ((rows.coeff i.as).mapId ⟨R⟩).hom := by
  apply Cat.Hom₂.ext
  exact congrArg Iso.hom (rows.readCoeffUnit units compositors R i.as.unop)
end AssembledUnitReadback

section NativeTowerComponents
variable {I : Type d} [Category.{hd} I]
  {A₀ A₁ A₂ B₀ B₁ B₂ : TheorySemantics.{d,hd,c,hc} I}
  (t₀ : A₀ ⟶ B₀) (t₁ : A₁ ⟶ B₁) (t₂ : A₂ ⟶ B₂)
  (p₀ : A₀ ⟶ A₁) (p₁ : A₁ ⟶ A₂) (p₂ : A₀ ⟶ A₂)
  (q₀ : B₀ ⟶ B₁) (q₁ : B₁ ⟶ B₂) (q₂ : B₀ ⟶ B₂)
  (μV : p₀ ≫ p₁ ≅ p₂) (μU : q₀ ≫ q₁ ≅ q₂)
  (χ₀ : t₀ ≫ q₀ ≅ p₀ ≫ t₁) (χ₁ : t₁ ≫ q₁ ≅ p₁ ≫ t₂)
  (χ₂ : t₀ ≫ q₂ ≅ p₂ ≫ t₂)

/-- The original tower relation at a single theory retains every native associator and scalar compositor. -/
def NativeTowerComponent (i : LocallyDiscrete Iᵒᵖ) : Prop :=
  (t₀.app i ◁ μU.hom.as.app i) ≫ χ₂.hom.as.app i =
    (α_ (t₀.app i) (q₀.app i) (q₁.app i)).inv ≫
    (χ₀.hom.as.app i ▷ q₁.app i) ≫
    (α_ (p₀.app i) (t₁.app i) (q₁.app i)).hom ≫
    (p₀.app i ◁ χ₁.hom.as.app i) ≫
    (α_ (p₀.app i) (p₁.app i) (t₂.app i)).inv ≫
    (μV.hom.as.app i ▷ t₂.app i)

/-- The full native tower comparison is abstract in the chosen mode and all its model rows. -/
def NativeTowerSquare : Prop :=
  (t₀ ◁ μU.hom) ≫ χ₂.hom =
    (α_ t₀ q₀ q₁).inv ≫ (χ₀.hom ▷ q₁) ≫
    (α_ p₀ t₁ q₁).hom ≫ (p₀ ◁ χ₁.hom) ≫
    (α_ p₀ p₁ t₂).inv ≫ (μV.hom ▷ t₂)

/-- Componentwise native tower relations generate equality of the whole modifications. -/
theorem nativeTowerSquareOfComponents
    (point : ∀ i, NativeTowerComponent t₀ t₁ t₂ p₀ p₁ p₂ q₀ q₁ q₂ μV μU χ₀ χ₁ χ₂ i) :
    NativeTowerSquare t₀ t₁ t₂ p₀ p₁ p₂ q₀ q₁ q₂ μV μU χ₀ χ₁ χ₂ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro i
  exact point i
end NativeTowerComponents

section CatNativeTower
variable {A₀ A₁ A₂ B₀ B₁ B₂ : Cat.{hc,c}}
  (t₀ : A₀ ⟶ B₀) (t₁ : A₁ ⟶ B₁) (t₂ : A₂ ⟶ B₂)
  (p₀ : A₀ ⟶ A₁) (p₁ : A₁ ⟶ A₂) (p₂ : A₀ ⟶ A₂)
  (q₀ : B₀ ⟶ B₁) (q₁ : B₁ ⟶ B₂) (q₂ : B₀ ⟶ B₂)
  (e₀ : t₀ ≫ q₀ = p₀ ≫ t₁) (e₁ : t₁ ≫ q₁ = p₁ ≫ t₂)
  (e₂ : t₀ ≫ q₂ = p₂ ≫ t₂)

/-- Pasting the two original square transports gives the same transport as the main composite square. -/
private theorem catCompositeSquare
    (composite : t₀ ≫ (q₀ ≫ q₁) = (p₀ ≫ p₁) ≫ t₂) :
    eqToHom composite =
      (α_ t₀ q₀ q₁).inv ≫ (eqToHom e₀ ▷ q₁) ≫
      (α_ p₀ t₁ q₁).hom ≫ (p₀ ◁ eqToHom e₁) ≫
      (α_ p₀ p₁ t₂).inv := by
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

/-- The main split-direction CompAt square generates the join-direction tower with both original scalar compositors intact. -/
theorem catNativeTowerFromSquare
    (σV : p₂ ≅ p₀ ≫ p₁) (σU : q₂ ≅ q₀ ≫ q₁)
    (composite : t₀ ≫ (q₀ ≫ q₁) = (p₀ ≫ p₁) ≫ t₂)
    (original : (t₀ ◁ σU.hom) ≫ eqToHom composite =
      eqToHom e₂ ≫ (σV.hom ▷ t₂)) :
    (t₀ ◁ σU.inv) ≫ eqToHom e₂ =
      (α_ t₀ q₀ q₁).inv ≫ (eqToHom e₀ ▷ q₁) ≫
      (α_ p₀ t₁ q₁).hom ≫ (p₀ ◁ eqToHom e₁) ≫
      (α_ p₀ p₁ t₂).inv ≫ (σV.inv ▷ t₂) := by
  have joined := congrArg
    (fun z => (t₀ ◁ σU.inv) ≫ z ≫ (σV.inv ▷ t₂)) original
  have pasted := catCompositeSquare
    (t₀ := t₀) (t₁ := t₁) (t₂ := t₂) (p₀ := p₀) (p₁ := p₁)
    (q₀ := q₀) (q₁ := q₁) (e₀ := e₀) (e₁ := e₁) (composite := composite)
  simpa only [Category.assoc, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight, Category.id_comp, Category.comp_id, pasted] using joined.symm

end CatNativeTower

section AssembledTowerReadback
variable {B : Type b} [Category.{hb} B] {J : Type d} [Category.{hd} J]
  (rows : TheoryRows.{b,hb,d,hd,c,hc} B Jᵒᵖ)
  (units : ∀ R, rows.UnitNatural R)
  (compositors : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), rows.CompNatural f g)

/-- Read the inverse assembled compositor through the existing main coefficient-composition readout. -/
theorem assembledCompInvHom {R S T : B} (f : R ⟶ S) (g : S ⟶ T)
    (i : LocallyDiscrete Jᵒᵖ) :
    ((rows.assemble units compositors).mapComp f.toLoc g.toLoc).inv.as.app i =
      ((rows.coeff i.as).mapComp f.toLoc g.toLoc).inv := by
  apply Cat.Hom₂.ext
  exact congrArg Iso.hom (rows.readCoeffComp units compositors f g i.as.unop)
end AssembledTowerReadback

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
