import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport

/-! # Original decorated records under the generated native joint comparison

The actual mode comparison is generated in the preceding module. Here its
original parameters, witnesses, gamma comparisons and independent extra rules
produce the same whole decorated and admitted comparison.
-/

universe c hc d hd b hb j hj u x
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section GeneratedChangeComparison

variable {B : Type b} [Category.{hb} B]
  {F G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}

/-- Apply the generated native comparison to all state arrows and all invertible state comparisons. -/
def comparisonOnChanges (H : FamilyComparison F G) :
    FamilyComparison (changeFamily F) (changeFamily G) where
  app a := mapChanges (H.app a)
  naturality f :=
    ((mapChangesComp (H.app _) (G.map f.toLoc).toFunctor).symm ≪≫
      mapChangesIso ((H.naturality f).symm) ≪≫
        mapChangesComp (F.map f.toLoc).toFunctor (H.app _)).symm
  unit a x := by
    apply Core.hom_ext
    apply Arrow.hom_ext
    · simpa only [changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α, Cat.Hom.id_toFunctor, mapChangesIso,
      Functor.mapArrowFunctor_obj, mapChangesId, Functor.id_obj, Functor.core_obj_of, Functor.mapArrow_obj,
      Functor.id_map, Arrow.mk_left, Arrow.mk_right, Quiver.Hom.comp_toLoc, Functor.toCatHom_toFunctor,
      Cat.Hom.comp_toFunctor, mapChangesComp, Functor.comp_obj, Functor.comp_map, Arrow.mk_hom,
      LocallyDiscrete.mkPseudofunctor_obj, LocallyDiscrete.mkPseudofunctor_map, LocallyDiscrete.id_as,
      Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, LocallyDiscrete.mkPseudofunctor_mapId,
      Cat.Hom.toNatIso_isoMk, Category.assoc, coreCategory_comp_iso, Core.isoMk_inv_iso, Core.isoMk_hom_iso,
      Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom,
      Arrow.comp_left, Arrow.isoMk_inv_left, Iso.refl_inv, Functor.mapArrowFunctor_map_app_left, Arrow.isoMk_hom_left,
      Iso.refl_hom, Category.comp_id, Category.id_comp, Functor.map_comp, Functor.core_map_iso_hom,
      Functor.mapArrow_map_left, CategoryTheory.Functor.map_id] using H.unit a x.of.left
    · simpa only [changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α, Cat.Hom.id_toFunctor, mapChangesIso,
      Functor.mapArrowFunctor_obj, mapChangesId, Functor.id_obj, Functor.core_obj_of, Functor.mapArrow_obj,
      Functor.id_map, Arrow.mk_left, Arrow.mk_right, Quiver.Hom.comp_toLoc, Functor.toCatHom_toFunctor,
      Cat.Hom.comp_toFunctor, mapChangesComp, Functor.comp_obj, Functor.comp_map, Arrow.mk_hom,
      LocallyDiscrete.mkPseudofunctor_obj, LocallyDiscrete.mkPseudofunctor_map, LocallyDiscrete.id_as,
      Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, LocallyDiscrete.mkPseudofunctor_mapId,
      Cat.Hom.toNatIso_isoMk, Category.assoc, coreCategory_comp_iso, Core.isoMk_inv_iso, Core.isoMk_hom_iso,
      Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom,
      Arrow.comp_right, Arrow.isoMk_inv_right, Iso.refl_inv, Functor.mapArrowFunctor_map_app_right, Arrow.isoMk_hom_right,
      Iso.refl_hom, Category.comp_id, Category.id_comp, Functor.map_comp, Functor.core_map_iso_hom,
      Functor.mapArrow_map_right, CategoryTheory.Functor.map_id] using H.unit a x.of.right
  composition := by
    intro a a' a'' f g x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · simpa only [changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α, Cat.Hom.id_toFunctor, mapChangesIso,
      Functor.mapArrowFunctor_obj, Quiver.Hom.comp_toLoc, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      mapChangesComp, Functor.comp_obj, Functor.core_obj_of, Functor.mapArrow_obj, Functor.id_obj, Functor.comp_map,
      Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, LocallyDiscrete.mkPseudofunctor_obj,
      LocallyDiscrete.mkPseudofunctor_map, LocallyDiscrete.comp_as, Quiver.Hom.toLoc_as, Functor.mapIso_symm,
      Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, LocallyDiscrete.mkPseudofunctor_mapComp,
      Cat.Hom.toNatIso_isoMk, Category.assoc, coreCategory_comp_iso, Core.isoMk_inv_iso, Core.isoMk_hom_iso,
      Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom,
      Arrow.comp_left, Arrow.isoMk_inv_left, Iso.refl_inv, Functor.mapArrowFunctor_map_app_left, Arrow.isoMk_hom_left,
      Iso.refl_hom, Category.comp_id, Category.id_comp, Functor.map_comp, Functor.core_map_iso_hom,
      Functor.mapArrow_map_left, CategoryTheory.Functor.map_id] using H.composition f g x.of.left
    · simpa only [changeFamily, mapChanges, Quiver.Hom.id_toLoc, Cat.of_α, Cat.Hom.id_toFunctor, mapChangesIso,
      Functor.mapArrowFunctor_obj, Quiver.Hom.comp_toLoc, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      mapChangesComp, Functor.comp_obj, Functor.core_obj_of, Functor.mapArrow_obj, Functor.id_obj, Functor.comp_map,
      Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, LocallyDiscrete.mkPseudofunctor_obj,
      LocallyDiscrete.mkPseudofunctor_map, LocallyDiscrete.comp_as, Quiver.Hom.toLoc_as, Functor.mapIso_symm,
      Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, LocallyDiscrete.mkPseudofunctor_mapComp,
      Cat.Hom.toNatIso_isoMk, Category.assoc, coreCategory_comp_iso, Core.isoMk_inv_iso, Core.isoMk_hom_iso,
      Iso.core_inv_app_iso_hom, Iso.symm_inv, Functor.mapIso_hom, Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom,
      Arrow.comp_right, Arrow.isoMk_inv_right, Iso.refl_inv, Functor.mapArrowFunctor_map_app_right, Arrow.isoMk_hom_right,
      Iso.refl_hom, Category.comp_id, Category.id_comp, Functor.map_comp, Functor.core_map_iso_hom,
      Functor.mapArrow_map_right, CategoryTheory.Functor.map_id] using H.composition f g x.of.right

end GeneratedChangeComparison

section RecordFamilyBase
variable {B : Type b} [Category.{hb} B]
  {G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (D : ParameterData.{c,hc,j,hj,b,hb} G) (coherent : ParameterCoherence D)

/-- The generated record unit retains the original native unit as its base component. -/
private theorem recordFamily_unit_base (a : B) (x : Records (D.decoration a)) :
    ((Cat.Hom.toNatIso ((recordFamily D coherent).mapId ⟨a⟩)).hom.app x).iso.hom.base =
      (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app x.of.base := rfl

/-- The generated record compositor retains the native compositor on the same original record. -/
private theorem recordFamily_comp_base {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
    (x : Records (D.decoration a)) :
    ((Cat.Hom.toNatIso ((recordFamily D coherent).mapComp f.toLoc g.toLoc)).hom.app x).iso.hom.base =
      (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app x.of.base := rfl

/-- The coefficient record map acts on native base arrows by the same original coefficient functor. -/
private theorem recordFamily_map_base {a a' : B} (f : a ⟶ a')
    {x y : Records (D.decoration a)} (γ : x ⟶ y) :
    (((recordFamily D coherent).map f.toLoc).toFunctor.map γ).iso.hom.base =
      (G.map f.toLoc).toFunctor.map γ.iso.hom.base := rfl
end RecordFamilyBase

section ContextRecordBase
variable {C : Type c} [Category.{hc} C] {D : Type c} [Category.{hc} D]
  (F : C ⥤ D)
  (JV : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{hj,j})
  (JU : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{hj,j})
  (parameters : JV ⟶ F.op.toPseudoFunctor.comp JU)

/-- The primitive parameter map retains exactly the actual native base comparison. -/
private theorem contextRecordMap_base {x y : Records JV} (γ : x ⟶ y) :
    ((recordMap F JV JU parameters).map γ).iso.hom.base = F.map γ.iso.hom.base := rfl
end ContextRecordBase

section GeneratedDecoratedComparison
variable {B : Type b} [Category.{hb} B]
  {GV GU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison GV GU)
  (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))

/-- The original context parameter map generates the entire record functor at each coefficient. -/
private abbrev contextRecords (a : B) :=
  recordMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a)

variable
  (square : ∀ {a a' : B} (f : a ⟶ a'),
    contextRecords H DV DU parameters a ⋙ ((recordFamily DU coherentU).map f.toLoc).toFunctor ≅
      ((recordFamily DV coherentV).map f.toLoc).toFunctor ⋙ contextRecords H DV DU parameters a')
  (squareBase : ∀ {a a' : B} (f : a ⟶ a') (x : Records (DV.decoration a)),
    ((square f).inv.app x).iso.hom.base = (H.naturality f).hom.app x.of.base)
  (unitFiber : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((square (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (compositionFiber : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((square (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (square g).inv.app (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map ((square f).inv.app x)).iso.hom.fiber))

/-- The generated square and original fiber relations produce whole record unit/tower coherence. -/
private def decoratedContextComparison :
    FamilyComparison (recordFamily DV coherentV) (recordFamily DU coherentU) where
  app a := contextRecords H DV DU parameters a
  naturality f := (square f).symm
  unit a x := by
    apply recordHom_ext _ _ ?_ (unitFiber a x)
    change ((square (𝟙 a)).inv.app x).iso.hom.base ≫
      ((Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.base =
      ((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.base
    rw [squareBase, recordFamily_unit_base, contextRecordMap_base, recordFamily_unit_base]
    exact H.unit a x.of.base
  composition := by
    intro a a' a'' f g x
    apply recordHom_ext _ _ ?_ (compositionFiber f g x)
    change ((square (f ≫ g)).inv.app x).iso.hom.base ≫
      ((Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.base =
      ((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x)).iso.hom.base ≫
        ((square g).inv.app (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x)).iso.hom.base ≫
        (((recordFamily DU coherentU).map g.toLoc).toFunctor.map ((square f).inv.app x)).iso.hom.base
    rw [squareBase, recordFamily_comp_base, contextRecordMap_base, recordFamily_comp_base,
      squareBase, recordFamily_map_base, squareBase]
    exact H.composition f g x.of.base
end GeneratedDecoratedComparison


section OriginalSquareGeneration
variable {B : Type b} [Category.{hb} B]
  {GV GU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison GV GU)
  (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
  (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))

/-- The prescribed witness components use exactly the same four original decorations and parameter maps as each native square. -/
def OriginalContextWitness : Type _ :=
  ∀ {a a' : B} (f : a ⟶ a') (x : Records (DV.decoration a)),
    ((recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj
      ((contextRecords H DV DU parameters a).obj x)).of.fiber ≅
      ((DU.decoration a').map
        (((H.naturality f).symm.app x.of.base).hom.op.toLoc)).toFunctor.obj
          ((contextRecords H DV DU parameters a').obj
            ((recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x)).of.fiber

variable (witness : OriginalContextWitness H DV DU parameters)

/-- Assemble the actual positive native square with the original witness component. -/
private def originalContextPoint {a a' : B} (f : a ⟶ a') (x : Records (DV.decoration a)) :=
  decoratedSquarePoint (H.app a) (GU.map f.toLoc).toFunctor
    (GV.map f.toLoc).toFunctor (H.app a') (H.naturality f).symm
    (DV.decoration a) (DU.decoration a) (DV.decoration a') (DU.decoration a')
    (parameters a) (DU.map f) (DV.map f) (parameters a') (witness f) x

/-- Only the original fiber comparison over every original decorated gamma is prescribed. -/
def OriginalContextFiberNatural : Prop :=
  ∀ {a a' : B} (f : a ⟶ a') {x y : Records (DV.decoration a)} (γ : x ⟶ y),
    HEq (((recordMap (GU.map f.toLoc).toFunctor
        (DU.decoration a) (DU.decoration a') (DU.map f)).map
          ((contextRecords H DV DU parameters a).map γ) ≫
        (originalContextPoint H DV DU parameters witness f y).hom).iso.hom.fiber)
      (((originalContextPoint H DV DU parameters witness f x).hom ≫
        (contextRecords H DV DU parameters a').map
          ((recordMap (GV.map f.toLoc).toFunctor
            (DV.decoration a) (DV.decoration a') (DV.map f)).map γ)).iso.hom.fiber)

variable (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)

/-- The original witness and gamma-fiber relation generate the whole positive record square; no square is an external input. -/
def originalContextSquare {a a' : B} (f : a ⟶ a') :
    contextRecords H DV DU parameters a ⋙
        recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f) ≅
      recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f) ⋙
        contextRecords H DV DU parameters a' :=
  decoratedSquare (H.app a) (GU.map f.toLoc).toFunctor
    (GV.map f.toLoc).toFunctor (H.app a') (H.naturality f).symm
    (DV.decoration a) (DU.decoration a) (DV.decoration a') (DU.decoration a')
    (parameters a) (DU.map f) (DV.map f) (parameters a') (witness f) (fiberNatural f)

/-- The generated inverse square retains exactly the computed native context comparison. -/
theorem originalContextSquare_base {a a' : B} (f : a ⟶ a')
    (x : Records (DV.decoration a)) :
    ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x).iso.hom.base =
      (H.naturality f).hom.app x.of.base := by
  let point : TotalEndpointIso (DU.decoration a')
      ((recordMap (GU.map f.toLoc).toFunctor
        (DU.decoration a) (DU.decoration a') (DU.map f)).obj
          ((contextRecords H DV DU parameters a).obj x)).of
      ((contextRecords H DV DU parameters a').obj
        ((recordMap (GV.map f.toLoc).toFunctor
          (DV.decoration a) (DV.decoration a') (DV.map f)).obj x)).of :=
    ⟨(H.naturality f).symm.app x.of.base, witness f x⟩
  exact TotalEndpointIso.toIso_inv_base point

variable (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (unitFiber : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (compositionFiber : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber))

/-- Original parameter data and their fiber-only relations generate the whole decorated FamilyComparison. -/
private def generatedDecoratedContextComparison :
    FamilyComparison (recordFamily DV coherentV) (recordFamily DU coherentU) :=
  decoratedContextComparison (H := H) (DV := DV) (DU := DU)
    (coherentV := coherentV) (coherentU := coherentU) (parameters := parameters)
    (square := fun f => originalContextSquare H DV DU parameters witness fiberNatural f)
    (squareBase := fun f x => originalContextSquare_base H DV DU parameters witness fiberNatural f x)
    (unitFiber := unitFiber) (compositionFiber := compositionFiber)
end OriginalSquareGeneration


section WholeComparisonEquations

variable {B : Type b} [Category.{hb} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  {G : Pseudofunctor (LocallyDiscrete B) Cat.{hd,d}}

/-- The component unit law is equality of the entire positive interchange/unit pastings. -/
theorem comparison_unit_whole (H : FamilyComparison F G) (a : B) :
    (H.naturality (𝟙 a)).symm ≪≫
        Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId ⟨a⟩)) (H.app a) ≪≫
        Functor.leftUnitor (H.app a) =
      Functor.isoWhiskerLeft (H.app a) (Cat.Hom.toNatIso (G.mapId ⟨a⟩)) ≪≫
        Functor.rightUnitor (H.app a) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  have unit := congrArg (fun k => (H.naturality (𝟙 a)).inv.app x ≫ k) (H.unit a x)
  simpa using unit.symm

/-- The generated composition law is equality of the whole join-direction interchange/tower pastings. -/
theorem comparison_tower_whole (H : FamilyComparison F G)
    {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'') :
    Functor.isoWhiskerLeft (H.app a) (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).symm ≪≫
        (H.naturality (f ≫ g)).symm =
      (Functor.associator (H.app a) (G.map f.toLoc).toFunctor (G.map g.toLoc).toFunctor).symm ≪≫
        Functor.isoWhiskerRight (H.naturality f).symm (G.map g.toLoc).toFunctor ≪≫
        Functor.associator (F.map f.toLoc).toFunctor (H.app a') (G.map g.toLoc).toFunctor ≪≫
        Functor.isoWhiskerLeft (F.map f.toLoc).toFunctor (H.naturality g).symm ≪≫
        (Functor.associator (F.map f.toLoc).toFunctor (F.map g.toLoc).toFunctor (H.app a'')).symm ≪≫
        Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).symm (H.app a'') := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let U := (H.naturality (f ≫ g)).app x
  let V := (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).app ((H.app a).obj x)
  let C := (H.app a'').mapIso ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app x)
  let D := (H.naturality g).app ((F.map f.toLoc).toFunctor.obj x)
  let E := (G.map g.toLoc).toFunctor.mapIso ((H.naturality f).app x)
  have equation : U ≪≫ V = C ≪≫ D ≪≫ E := Iso.ext (H.composition f g x)
  have inverse := congrArg Iso.inv equation
  simpa [U, V, C, D, E, Category.assoc] using inverse

end WholeComparisonEquations

section GeneratedAdmittedComparison

variable {B : Type b} [Category.{hb} B]
  {F G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}

/-- Original coefficient and context extra closure restrict the generated comparison, keeping its original arrows and equations. -/
private def admittedContextComparison
    (H : FamilyComparison F G)
    (PV : F.ObjectProperty) (PU : G.ObjectProperty)
    [PV.IsClosedUnderMapObj] [PU.IsClosedUnderMapObj]
    (keep : ∀ a (x : F.obj ⟨a⟩), PV.prop ⟨a⟩ x → PU.prop ⟨a⟩ ((H.app a).obj x)) :
    FamilyComparison PV.fullsubcategory PU.fullsubcategory where
  app a := (PU.prop ⟨a⟩).lift
    ((PV.prop ⟨a⟩).ι ⋙ H.app a)
    (fun x => keep a x.obj x.property)
  naturality f := NatIso.ofComponents
    (fun x => ObjectProperty.isoMk _ ((H.naturality f).app x.obj))
    (by
      intro x y γ
      apply ObjectProperty.hom_ext
      exact (H.naturality f).hom.naturality γ.hom)
  unit a x := by
    apply ObjectProperty.hom_ext
    exact H.unit a x.obj
  composition := by
    intro a a' a'' f g x
    apply ObjectProperty.hom_ext
    exact H.composition f g x.obj

end GeneratedAdmittedComparison

section OriginalJointResultTypes
variable {B : Type b} [Category.{hb} B]
  {GV GU : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison GV GU)

/-- A dependent function type over exactly the original decorations, witness components and fiber relations. -/
private abbrev OriginalJointComparisonResult : Type _ :=
  ∀ (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
    (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness H DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (_ : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (_ : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber)),
    FamilyComparison (recordFamily DV coherentV) (recordFamily DU coherentU)

/-- Apply the existing generated record constructor once while the native comparison and all original types remain abstract. -/
private def generatedOriginalJointComparison : OriginalJointComparisonResult H := by
  intro DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber
  exact generatedDecoratedContextComparison (H := H) (DV := DV) (DU := DU)
    (parameters := parameters) (witness := witness) (fiberNatural := fiberNatural)
    (coherentV := coherentV) (coherentU := coherentU)
    (unitFiber := unitFiber) (compositionFiber := compositionFiber)

/-- Original extra-rule closure extends the same original data, without any isomorphism-closure condition. -/
private abbrev OriginalAdmittedJointComparisonResult : Type _ :=
  ∀ (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
    (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness H DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (_ : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (_ : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : B} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : B} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (_ : ∀ a x, extraV a x → extraU a ((contextRecords H DV DU parameters a).obj x)),
    FamilyComparison (admittedFamily DV coherentV extraV keepV)
      (admittedFamily DU coherentU extraU keepU)

/-- The same generated original record comparison restricts using only the original independent extra closure. -/
private def generatedOriginalAdmittedJointComparison : OriginalAdmittedJointComparisonResult H := by
  intro DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber
    extraV extraU keepV keepU keepContext
  let original := generatedDecoratedContextComparison (H := H) (DV := DV) (DU := DU)
    (parameters := parameters) (witness := witness) (fiberNatural := fiberNatural)
    (coherentV := coherentV) (coherentU := coherentU)
    (unitFiber := unitFiber) (compositionFiber := compositionFiber)
  let PV := extraProperty DV coherentV extraV
  let PU := extraProperty DU coherentU extraU
  letI : PV.IsClosedUnderMapObj := ⟨fun h f => keepV f.as _ h⟩
  letI : PU.IsClosedUnderMapObj := ⟨fun h f => keepU f.as _ h⟩
  exact admittedContextComparison original PV PU keepContext

/-- The original-input telescope states the exact commuting square of the same generated admitted Φ. -/
private abbrev OriginalAdmittedJointReadoutResult : Prop :=
  ∀ (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
    (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness H DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (unitFiber : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (compositionFiber : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : B} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : B} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a ((contextRecords H DV DU parameters a).obj x)) (a : B),
    (generatedOriginalAdmittedJointComparison H DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber extraV extraU keepV keepU keepContext).app a ⋙
        (admittedReadout DU coherentU extraU keepU).app a =
      (admittedReadout DV coherentV extraV keepV).app a ⋙ H.app a

/-- Projection of the same generated admitted comparison is the original recordMap projection square. -/
private theorem generatedOriginalAdmittedJointComparison_readout : OriginalAdmittedJointReadoutResult H := by
  intro DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber
    extraV extraU keepV keepU keepContext a
  change (ObjectProperty.ι (show ObjectProperty (Records (DV.decoration a)) from extraV a)) ⋙
      (recordMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a) ⋙
        projection (DU.decoration a)) =
    (ObjectProperty.ι (show ObjectProperty (Records (DV.decoration a)) from extraV a)) ⋙ (projection (DV.decoration a) ⋙ H.app a)
  exact congrArg (fun F : Records (DV.decoration a) ⥤ GU.obj ⟨a⟩ => (ObjectProperty.ι (show ObjectProperty (Records (DV.decoration a)) from extraV a)) ⋙ F)
    (recordMap_projection (H.app a) (DV.decoration a) (DU.decoration a) (parameters a))

/-- The same generated app is precisely the full original recordMap lift, retaining its witness data. -/
private abbrev OriginalAdmittedJointAppResult : Prop :=
  ∀ (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
    (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness H DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (unitFiber : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (compositionFiber : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : B} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : B} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a ((contextRecords H DV DU parameters a).obj x)) (a : B),
    (generatedOriginalAdmittedJointComparison H DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber extraV extraU keepV keepU keepContext).app a =
      ObjectProperty.lift
        (show ObjectProperty (Records (DU.decoration a)) from extraU a)
        (ObjectProperty.ι (show ObjectProperty (Records (DV.decoration a)) from extraV a) ⋙
          recordMap (H.app a) (DV.decoration a) (DU.decoration a) (parameters a))
        (fun x => keepContext a x.obj x.property)

/-- The app readout is definitional at abstract original data, before any concrete mode is substituted. -/
private theorem generatedOriginalAdmittedJointComparison_app : OriginalAdmittedJointAppResult H := by
  intro DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber
    extraV extraU keepV keepU keepContext a
  rfl

/-- The same generated naturality keeps the entire original decorated comparison, not only its base arrow. -/
private abbrev OriginalAdmittedJointComparisonResultOfNaturality : Prop :=
  ∀ (DV : ParameterData.{c,hc,j,hj,b,hb} GV) (DU : ParameterData.{c,hc,j,hj,b,hb} GU)
    (parameters : ∀ a, DV.decoration a ⟶ (H.app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness H DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural H DV DU parameters witness)
    (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (unitFiber : ∀ (a : B) (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (𝟙 a)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapId ⟨a⟩)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a).map
        ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapId ⟨a⟩)).hom.app x)).iso.hom.fiber))
  (compositionFiber : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'')
      (x : Records (DV.decoration a)),
    HEq (((originalContextSquare H DV DU parameters witness fiberNatural (f ≫ g)).inv.app x ≫
      (Cat.Hom.toNatIso ((recordFamily DU coherentU).mapComp f.toLoc g.toLoc)).hom.app
        ((contextRecords H DV DU parameters a).obj x)).iso.hom.fiber)
      (((contextRecords H DV DU parameters a'').map
          ((Cat.Hom.toNatIso ((recordFamily DV coherentV).mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (originalContextSquare H DV DU parameters witness fiberNatural g).inv.app
          (((recordFamily DV coherentV).map f.toLoc).toFunctor.obj x) ≫
        ((recordFamily DU coherentU).map g.toLoc).toFunctor.map
          ((originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x)).iso.hom.fiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : B} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap (GV.map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : B} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap (GU.map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a ((contextRecords H DV DU parameters a).obj x)) {a a' : B} (f : a ⟶ a')
      (x : (admittedFamily DV coherentV extraV keepV).obj ⟨a⟩),
    (ObjectProperty.ι (show ObjectProperty (Records (DU.decoration a')) from extraU a')).map
      (((generatedOriginalAdmittedJointComparison H DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber extraV extraU keepV keepU keepContext).naturality f).hom.app x) =
      (originalContextSquare H DV DU parameters witness fiberNatural f).inv.app x.obj

/-- The comparison readout is the exact chosen original square; its original fiber and all gamma components remain intact. -/
private theorem generatedOriginalAdmittedJointComparison_comparison :
    OriginalAdmittedJointComparisonResultOfNaturality H := by
  intro DV DU parameters witness fiberNatural coherentV coherentU unitFiber compositionFiber
    extraV extraU keepV keepU keepContext a a' f x
  rfl
/-- Public original-data constructor for the existing admitted comparison.
This helper exposes the checked factory; each actual-mode terminal constructs
its native comparison internally before supplying the original decorations. -/
def originalAdmittedJointComparison : OriginalAdmittedJointComparisonResult H :=
  generatedOriginalAdmittedJointComparison H

/-- The public constructor keeps the original whole admitted readout square. -/
theorem originalAdmittedJointComparison_readout : OriginalAdmittedJointReadoutResult H :=
  generatedOriginalAdmittedJointComparison_readout H

/-- The public constructor acts by the same original record map at each fiber. -/
theorem originalAdmittedJointComparison_app : OriginalAdmittedJointAppResult H :=
  generatedOriginalAdmittedJointComparison_app H

/-- The public constructor keeps the same original witness/gamma comparison. -/
theorem originalAdmittedJointComparison_comparison :
    OriginalAdmittedJointComparisonResultOfNaturality H :=
  generatedOriginalAdmittedJointComparison_comparison H

end OriginalJointResultTypes

section ActualOriginalJointComparisons
variable {K : Type d} [Category.{hd} K]

/-- Generate the tensor decorated comparison from actual native transport and every original parameter/witness component. -/
def tensorOriginalJointComparison {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    OriginalJointComparisonResult (comparisonOnChanges (tensorContextJointComparison A inside)) :=
  generatedOriginalJointComparison (comparisonOnChanges (tensorContextJointComparison A inside))

/-- Generate the tensor admitted comparison from the same original records and independent extra-rule closure. -/
def tensorAdmittedJointComparison {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResult (comparisonOnChanges (tensorContextJointComparison A inside)) :=
  generatedOriginalAdmittedJointComparison (comparisonOnChanges (tensorContextJointComparison A inside))

/-- Generate the specified decorated comparison from actual native transport and every original parameter/witness component. -/
def specifiedOriginalJointComparison {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    OriginalJointComparisonResult (comparisonOnChanges (specifiedContextJointComparison D inside)) :=
  generatedOriginalJointComparison (comparisonOnChanges (specifiedContextJointComparison D inside))

/-- Generate the specified admitted comparison from the same original records and independent extra-rule closure. -/
def specifiedAdmittedJointComparison {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResult (comparisonOnChanges (specifiedContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison (comparisonOnChanges (specifiedContextJointComparison D inside))

/-- Generate the copying decorated comparison from actual native transport and every original parameter/witness component. -/
def copyingOriginalJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalJointComparisonResult (comparisonOnChanges (copyingContextJointComparison D inside)) :=
  generatedOriginalJointComparison (comparisonOnChanges (copyingContextJointComparison D inside))

/-- Generate the copying admitted comparison from the same original records and independent extra-rule closure. -/
def copyingAdmittedJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResult (comparisonOnChanges (copyingContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison (comparisonOnChanges (copyingContextJointComparison D inside))

/-- Generate the set decorated comparison from actual native transport and every original parameter/witness component. -/
def setOriginalJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalJointComparisonResult (comparisonOnChanges (setContextJointComparison D L inside)) :=
  generatedOriginalJointComparison (comparisonOnChanges (setContextJointComparison D L inside))

/-- Generate the set admitted comparison from the same original records and independent extra-rule closure. -/
def setAdmittedJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResult (comparisonOnChanges (setContextJointComparison D L inside)) :=
  generatedOriginalAdmittedJointComparison (comparisonOnChanges (setContextJointComparison D L inside))

/-- The tensor actual admitted transport commutes with its same generated Φ on every original record. -/
theorem tensorAdmittedJointComparison_readout {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    OriginalAdmittedJointReadoutResult (comparisonOnChanges (tensorContextJointComparison A inside)) :=
  generatedOriginalAdmittedJointComparison_readout (comparisonOnChanges (tensorContextJointComparison A inside))

/-- The specified actual admitted transport commutes with its same generated Φ on every original record. -/
theorem specifiedAdmittedJointComparison_readout {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointReadoutResult (comparisonOnChanges (specifiedContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_readout (comparisonOnChanges (specifiedContextJointComparison D inside))

/-- The copying actual admitted transport commutes with its same generated Φ on every original record. -/
theorem copyingAdmittedJointComparison_readout (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointReadoutResult (comparisonOnChanges (copyingContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_readout (comparisonOnChanges (copyingContextJointComparison D inside))

/-- The set actual admitted transport commutes with its same generated Φ on every original record. -/
theorem setAdmittedJointComparison_readout (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointReadoutResult (comparisonOnChanges (setContextJointComparison D L inside)) :=
  generatedOriginalAdmittedJointComparison_readout (comparisonOnChanges (setContextJointComparison D L inside))

/-- The tensor actual app is the same original record and witness map. -/
theorem tensorAdmittedJointComparison_app {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    OriginalAdmittedJointAppResult (comparisonOnChanges (tensorContextJointComparison A inside)) :=
  generatedOriginalAdmittedJointComparison_app (comparisonOnChanges (tensorContextJointComparison A inside))

/-- The tensor actual coefficient/context comparison is the same full original decorated gamma. -/
theorem tensorAdmittedJointComparison_comparison {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResultOfNaturality (comparisonOnChanges (tensorContextJointComparison A inside)) :=
  generatedOriginalAdmittedJointComparison_comparison (comparisonOnChanges (tensorContextJointComparison A inside))

/-- The specified actual app is the same original record and witness map. -/
theorem specifiedAdmittedJointComparison_app {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointAppResult (comparisonOnChanges (specifiedContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_app (comparisonOnChanges (specifiedContextJointComparison D inside))

/-- The specified actual coefficient/context comparison is the same full original decorated gamma. -/
theorem specifiedAdmittedJointComparison_comparison {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResultOfNaturality (comparisonOnChanges (specifiedContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_comparison (comparisonOnChanges (specifiedContextJointComparison D inside))

/-- The copying actual app is the same original record and witness map. -/
theorem copyingAdmittedJointComparison_app (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointAppResult (comparisonOnChanges (copyingContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_app (comparisonOnChanges (copyingContextJointComparison D inside))

/-- The copying actual coefficient/context comparison is the same full original decorated gamma. -/
theorem copyingAdmittedJointComparison_comparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResultOfNaturality (comparisonOnChanges (copyingContextJointComparison D inside)) :=
  generatedOriginalAdmittedJointComparison_comparison (comparisonOnChanges (copyingContextJointComparison D inside))

/-- The set actual app is the same original record and witness map. -/
theorem setAdmittedJointComparison_app (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointAppResult (comparisonOnChanges (setContextJointComparison D L inside)) :=
  generatedOriginalAdmittedJointComparison_app (comparisonOnChanges (setContextJointComparison D L inside))

/-- The set actual coefficient/context comparison is the same full original decorated gamma. -/
theorem setAdmittedJointComparison_comparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    OriginalAdmittedJointComparisonResultOfNaturality (comparisonOnChanges (setContextJointComparison D L inside)) :=
  generatedOriginalAdmittedJointComparison_comparison (comparisonOnChanges (setContextJointComparison D L inside))
end ActualOriginalJointComparisons

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
