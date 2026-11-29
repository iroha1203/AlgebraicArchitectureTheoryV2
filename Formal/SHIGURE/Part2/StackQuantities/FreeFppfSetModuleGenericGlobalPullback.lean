import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGlobalPullback

/-! # Pullback of arbitrary original globally split set carriers -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- Original sheaf transport identifies the two identity-cover label readings. -/
private theorem globalCross_natural {T : Scheme.{u}} (D D' : FppfSetCarrier T)
    (α : D ≅ D') {X : Type u} (e' : D'.val ≅ splitSetPresheaf T X) :
    let e := (sheafToPresheaf _ _).mapIso α ≪≫ e'
    ((FppfSetSplitting.ofGlobalSplit D e).setCrossIso
      (FppfSetSplitting.ofGlobalSplit D' e') α (𝟙 T)
      PUnit.unit PUnit.unit (𝟙 T) (𝟙 T) (Category.id_comp _) (Category.id_comp _)).hom.val =
        𝟙 (splitSetPresheaf T X) := by
  dsimp only
  apply NatTrans.ext
  funext U s
  simp [FppfSetSplitting.setCrossIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.ofGlobalSplit,
    splitFppfSetPullbackIso]
  let V := (Over.map (𝟙 T)).obj U.unop
  have h := congrFun (α.hom.val.naturality ((Over.mapId T).inv.app V).op)
    (D.val.map ((Over.mapId T).hom.app V).op
      (α.inv.val.app (op V) (e'.inv.app (op V) s)))
  dsimp only [types_comp_apply] at h
  change e'.hom.app (op V)
    (D'.val.map ((Over.mapId T).inv.app V).op
      (α.hom.val.app (op ((Over.map (𝟙 T)).obj V))
        (D.val.map ((Over.mapId T).hom.app V).op
          (α.inv.val.app (op V) (e'.inv.app (op V) s))))) = s
  rw [← h]
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, Iso.inv_hom_id_app,
    op_id, FunctorToTypes.map_id_apply]
  have hα := congrFun (congrArg (fun z => z.val.app (op V)) α.inv_hom_id)
    (e'.inv.app (op V) s)
  change α.hom.val.app (op V) (α.inv.val.app (op V) (e'.inv.app (op V) s)) =
    e'.inv.app (op V) s at hα
  change e'.hom.app (op V)
    (α.hom.val.app (op V) (α.inv.val.app (op V) (e'.inv.app (op V) s))) = s
  rw [hα]
  exact congrFun (e'.inv_hom_id_app (op V)) s

/-- The native unit transports a commuting readout to the original objects. -/
private theorem unit_readout_natural {C : Type*} [Category C]
    (G : C ⥤ C) (ε : G ≅ 𝟭 C) {A B X : C}
    (m : A ⟶ B) (a : G.obj A ⟶ X) (b : G.obj B ⟶ X)
    (h : G.map m ≫ b = a) :
    m ≫ ε.inv.app B ≫ b = ε.inv.app A ≫ a := by
  have hn := ε.inv.naturality m
  change m ≫ ε.inv.app B = ε.inv.app A ≫ G.map m at hn
  rw [← Category.assoc, hn, Category.assoc, h]

/-- The actual local descent counits commute with original sheaf transport. -/
private theorem globalReadout_natural {T : Scheme.{u}} (D D' : FppfSetCarrier T)
    (α : D ≅ D') {X : Type u} (e' : D'.val ≅ splitSetPresheaf T X) :
    let e := (sheafToPresheaf _ _).mapIso α ≪≫ e'
    let s := FppfSetSplitting.ofGlobalSplit D e
    let t := FppfSetSplitting.ofGlobalSplit D' e'
    (s.descendedIso t α).hom.hom ≫
        (Scheme.Modules.pullbackId T).inv.app t.descendedModule.obj ≫
          (t.descendedLocalIso PUnit.unit).hom =
      (Scheme.Modules.pullbackId T).inv.app s.descendedModule.obj ≫
        (s.descendedLocalIso PUnit.unit).hom := by
  let e := (sheafToPresheaf _ _).mapIso α ≪≫ e'
  let s := FppfSetSplitting.ofGlobalSplit D e
  let t := FppfSetSplitting.ofGlobalSplit D' e'
  have h := s.descendedIso_linearTest t α (𝟙 T)
    PUnit.unit PUnit.unit (𝟙 T) (𝟙 T) (Category.id_comp _) (Category.id_comp _)
  have hs := s.linearTestIso_local PUnit.unit
  have ht := t.linearTestIso_local PUnit.unit
  change s.linearTestIso (𝟙 T) PUnit.unit (𝟙 T) _ =
    s.descendedLocalIso PUnit.unit at hs
  change t.linearTestIso (𝟙 T) PUnit.unit (𝟙 T) _ =
    t.descendedLocalIso PUnit.unit at ht
  rw [hs, ht, globalCross_natural D D' α e', splitSetFreeModuleMap_id T X] at h
  have h' := h.trans (Category.comp_id (obj := T.Modules)
    (s.descendedLocalIso PUnit.unit).hom)
  exact unit_readout_natural (Scheme.Modules.pullback (𝟙 T))
    (Scheme.Modules.pullbackId T) _ _ _ h'

/-- The chosen and global splitting comparisons factor the same descended map. -/
private theorem descendedIso_global_factor {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s t : FppfSetSplitting D)
    (s' t' : FppfSetSplitting D') (α : D ≅ D') :
    s.descendedIso s' α ≪≫ s'.changeSplitting t' =
      s.changeSplitting t ≪≫ t.descendedIso t' α := by
  rw [← s'.descendedIso_refl_eq_change t', ← s.descendedIso_refl_eq_change t,
    s.descendedIso_comp s' t' α (Iso.refl _),
    s.descendedIso_comp t t' (Iso.refl _) α]
  simp only [Iso.trans_refl, Iso.refl_trans]

/-- A common comparison followed by a natural readout gives equal global arrows. -/
private theorem iso_readout_factor {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B D H : C} {X : E}
    (a : A ≅ B) (b : B ≅ H) (c : A ≅ D) (d : D ≅ H)
    (h : a ≪≫ b = c ≪≫ d) (r : F.obj H ⟶ X) (q : F.obj D ⟶ X)
    (hd : F.map d.hom ≫ r = q) :
    F.map a.hom ≫ F.map b.hom ≫ r = F.map c.hom ≫ q := by
  rw [← hd, ← Category.assoc, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun z => F.map z.hom ≫ r) h

/-- An isomorphism of the original set sheaves commutes with its actual
global-splitting free-module readout. -/
theorem freeFppfSetModuleSplitIso_naturality {T : Scheme.{u}}
    (D D' : FppfSetCarrier T) (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit)
    (α : D ≅ D') {X : Type u} (e' : D'.val ≅ splitSetPresheaf T X) :
    (freeFppfSetModuleIso D D' hD hD' α).hom ≫
        (freeFppfSetModuleSplitIso D' hD' e').hom =
      (freeFppfSetModuleSplitIso D hD ((sheafToPresheaf _ _).mapIso α ≪≫ e')).hom := by
  let e := (sheafToPresheaf _ _).mapIso α ≪≫ e'
  let s := D.splitting hD
  let s' := D'.splitting hD'
  let t := FppfSetSplitting.ofGlobalSplit D e
  let t' := FppfSetSplitting.ofGlobalSplit D' e'
  exact iso_readout_factor (ObjectProperty.ι _)
    (s.descendedIso s' α) (s'.changeSplitting t') (s.changeSplitting t)
    (t.descendedIso t' α) (descendedIso_global_factor s t s' t' α)
    ((Scheme.Modules.pullbackId T).inv.app t'.descendedModule.obj ≫
      (t'.descendedLocalIso PUnit.unit).hom)
    ((Scheme.Modules.pullbackId T).inv.app t.descendedModule.obj ≫
      (t.descendedLocalIso PUnit.unit).hom)
    (globalReadout_natural D D' α e')

/-- Lifting the actual presheaf splitting and forgetting it recovers that splitting. -/
private theorem raw_preimageIso {T : Scheme.{u}} (D : FppfSetCarrier T)
    {X : Type u} (e : D.val ≅ splitSetPresheaf T X) :
    (sheafToPresheaf _ _).mapIso
      ((fullyFaithfulSheafToPresheaf _ _).preimageIso e : D ≅ splitFppfSet T X) = e := by
  apply Iso.ext
  exact (fullyFaithfulSheafToPresheaf (fppfTopology.over T) (Type u)).map_preimage
    (X := D) (Y := splitFppfSet T X) e.hom

/-- The original global readout factors through its actual constant set sheaf. -/
private theorem splitIso_factor_constant {T : Scheme.{u}}
    (D : FppfSetCarrier T) (hD : D.IsLocallySplit) {X : Type u}
    (e : D.val ≅ splitSetPresheaf T X) (hX : (splitFppfSet T X).IsLocallySplit) :
    (freeFppfSetModuleSplitIso D hD e).hom =
      (freeFppfSetModuleIso D (splitFppfSet T X) hD hX
        ((fullyFaithfulSheafToPresheaf _ _).preimageIso e)).hom ≫
          (freeFppfSetModuleSplitIso (splitFppfSet T X) hX (Iso.refl _)).hom := by
  have h := freeFppfSetModuleSplitIso_naturality D (splitFppfSet T X) hD hX
    ((fullyFaithfulSheafToPresheaf _ _).preimageIso e) (Iso.refl _)
  have he : (sheafToPresheaf _ _).mapIso
      ((fullyFaithfulSheafToPresheaf _ _).preimageIso e : D ≅ splitFppfSet T X) ≪≫
        Iso.refl (splitSetPresheaf T X) = e :=
    (Iso.trans_refl _).trans (raw_preimageIso D e)
  exact (h.trans (congrArg
    (fun q : D.val ≅ splitSetPresheaf T X => (freeFppfSetModuleSplitIso D hD q).hom)
    he)).symm

/-- Transporting an original splitting gives the same comparison to its labels. -/
private theorem splitIso_transport_factor {T : Scheme.{u}}
    (D D' : FppfSetCarrier T) (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit)
    {X : Type u} (hX : (splitFppfSet T X).IsLocallySplit)
    (α : D ≅ D') (β : D ≅ splitFppfSet T X) :
    (freeFppfSetModuleIso D D' hD hD' α).hom ≫
        (freeFppfSetModuleSplitIso D' hD' ((sheafToPresheaf _ _).mapIso
          (α.symm ≪≫ β))).hom =
      (freeFppfSetModuleIso D (splitFppfSet T X) hD hX β).hom ≫
        (freeFppfSetModuleSplitIso (splitFppfSet T X) hX (Iso.refl _)).hom := by
  have h₁ := freeFppfSetModuleSplitIso_naturality D D' hD hD' α
    ((sheafToPresheaf _ _).mapIso (α.symm ≪≫ β))
  have h₂ := freeFppfSetModuleSplitIso_naturality D (splitFppfSet T X) hD hX β
    (Iso.refl _)
  have hi : (sheafToPresheaf _ _).mapIso α ≪≫
      (sheafToPresheaf _ _).mapIso (α.symm ≪≫ β) =
        (sheafToPresheaf _ _).mapIso β := by
    rw [← CategoryTheory.Functor.mapIso_trans]
    simp only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  rw [hi] at h₁
  have hi₂ : (sheafToPresheaf _ _).mapIso β ≪≫ Iso.refl (splitSetPresheaf T X) =
      (sheafToPresheaf _ _).mapIso β := Iso.trans_refl _
  exact h₁.trans (h₂.trans (congrArg
    (fun q : D.val ≅ splitSetPresheaf T X => (freeFppfSetModuleSplitIso D hD q).hom)
    hi₂)).symm

/-- The constant sheaf comparison is the identity on the actual label sheaf. -/
private theorem splitSetPullback_refl {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    splitFppfSetPullbackIso f X = Iso.refl (splitFppfSet T' X) := by
  apply Iso.ext
  rfl

/-- Naturality and the constant readout square imply the original-carrier square. -/
private theorem global_pullback_factor_chase {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B X : C} {A' B' X' : E}
    (i : A ⟶ X) (a : A ⟶ B) (r : B ⟶ X)
    (b : F.obj A ⟶ A') (c : F.obj B ⟶ B') (d : A' ⟶ B')
    (r' : B' ⟶ X') (k : F.obj X ⟶ X') (z : A' ⟶ X')
    (hi : i = a ≫ r) (hn : F.map a ≫ c = b ≫ d)
    (hc : F.map r ≫ k = c ≫ r') (hz : z = d ≫ r') :
    F.map i ≫ k = b ≫ z := by
  rw [hi, CategoryTheory.Functor.map_comp, Category.assoc, hc,
    ← Category.assoc, hn, Category.assoc, ← hz]

/-- The original global splitting commutes with arbitrary scheme pullback and
the original Cartesian set-sheaf isomorphism. The output splitting is constructed
from those data; label sets and locally split carriers are arbitrary. -/
theorem freeFppfSetModuleSplitIso_pullback_transport
    {T T' : Scheme.{u}} (f : T' ⟶ T)
    (D : FppfSetCarrier T) (D' : FppfSetCarrier T')
    (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit)
    {X : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (α : (fppfTopology.overMapPullback (Type u) f).obj D ≅ D') :
    let H := fppfTopology.overMapPullback (Type u) f
    let eSheaf : D ≅ splitFppfSet T X :=
      (fullyFaithfulSheafToPresheaf _ _).preimageIso e
    let ePull : D'.val ≅ splitSetPresheaf T' X :=
      (sheafToPresheaf _ _).mapIso
        (α.symm ≪≫ H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X)
    (Scheme.Modules.pullback f).map (freeFppfSetModuleSplitIso D hD e).hom ≫
        (splitFreeModulePullbackIso f X).hom =
      (freeFppfSetModulePullbackIso D hD f).hom ≫
        (freeFppfSetModuleIso (H.obj D) D' (hD.pullback f) hD' α).hom ≫
          (freeFppfSetModuleSplitIso D' hD' ePull).hom := by
  dsimp only
  let H := fppfTopology.overMapPullback (Type u) f
  let eSheaf : D ≅ splitFppfSet T X :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso e
  let hX := (FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X)
    (Iso.refl (splitSetPresheaf T X))).isLocallySplit
  let hX' : (splitFppfSet T' X).IsLocallySplit := hX.pullback f
  have hi := splitIso_factor_constant D hD e hX
  have hn := congrArg Iso.hom
    (freeFppfSetModuleIso_pullback D (splitFppfSet T X) hD hX eSheaf f)
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hn
  have hc := freeFppfSetModuleSplitIso_constant_pullback f X hX hX'
  have hz := splitIso_transport_factor (H.obj D) D' (hD.pullback f) hD'
    hX' α (H.mapIso eSheaf)
  have hePull : (sheafToPresheaf _ _).mapIso
      (α.symm ≪≫ H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X) =
        (sheafToPresheaf _ _).mapIso (α.symm ≪≫ H.mapIso eSheaf) := by
    have hb : H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X = H.mapIso eSheaf :=
      (congrArg
        (fun c : splitFppfSet T' X ≅ splitFppfSet T' X =>
          (H.mapIso eSheaf : H.obj D ≅ splitFppfSet T' X) ≪≫ c)
        (splitSetPullback_refl f X)).trans (Iso.trans_refl _)
    exact congrArg
      (fun b : H.obj D ≅ splitFppfSet T' X => (sheafToPresheaf _ _).mapIso (α.symm ≪≫ b)) hb
  have hread := congrArg
    (fun q : D'.val ≅ splitSetPresheaf T' X => (freeFppfSetModuleSplitIso D' hD' q).hom)
    hePull
  have hz' := (congrArg
    ((freeFppfSetModuleIso (H.obj D) D' (hD.pullback f) hD' α).hom ≫ ·) hread).trans hz
  exact global_pullback_factor_chase (Scheme.Modules.pullback f)
    (freeFppfSetModuleSplitIso D hD e).hom
    (freeFppfSetModuleIso D (splitFppfSet T X) hD hX eSheaf).hom
    (freeFppfSetModuleSplitIso (splitFppfSet T X) hX (Iso.refl _)).hom
    (freeFppfSetModulePullbackIso D hD f).hom
    (freeFppfSetModulePullbackIso (splitFppfSet T X) hX f).hom
    (freeFppfSetModuleIso (H.obj D) (splitFppfSet T' X) (hD.pullback f) hX'
      (H.mapIso eSheaf)).hom
    (freeFppfSetModuleSplitIso (splitFppfSet T' X) hX' (Iso.refl _)).hom
    (splitFreeModulePullbackIso f X).hom
    ((freeFppfSetModuleIso (H.obj D) D' (hD.pullback f) hD' α).hom ≫
      (freeFppfSetModuleSplitIso D' hD'
        ((sheafToPresheaf _ _).mapIso
          (α.symm ≪≫ H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X))).hom)
    hi hn hc hz'

end SHIGURE.StackQuantities
