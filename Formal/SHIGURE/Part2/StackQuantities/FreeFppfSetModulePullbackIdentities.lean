import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackIdentityReadout

/-! # Identity for the actual free-module pullback

The global identity comparison is determined by its actual chart readouts.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- If an fppf cover has compatible legs into the identity-pulled splitting, the
descended identity pullback followed by the set-sheaf unit comparison is the module pullback unit map. -/
private theorem FppfSetSplitting.descendedPullback_identity_hom_of_cover {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (cover : FppfCover.{u,u} T)
    (idx : cover.I₀ → s.cover.I₀)
    (a : ∀ i, cover.X i ⟶ (s.cover.pullback₁ (𝟙 T)).X (idx i))
    (ha : ∀ i, a i ≫ (s.cover.pullback₁ (𝟙 T)).f (idx i) = cover.f i)
    (hb : ∀ i, (a i ≫ s.cover.pullbackHom (𝟙 T) (idx i)) ≫ s.cover.f (idx i) = cover.f i) :
    (s.descendedPullbackIso (𝟙 T)).hom.hom ≫
      ((s.pullback (𝟙 T)).descendedIso s
        ((fppfTopology.overMapPullbackId (Type u) T).app D)).hom.hom =
      (Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj := by
  apply moduleHom_ext cover
    (IsQuasiCoherentModule.pullback (f := 𝟙 T) s.descendedModule.property)
    s.descendedModule.property
  intro i
  exact s.descendedPullback_identity_local_hom (cover.f i) (idx i) (a i) (ha i) (hb i)

/-- The canonical lifts of the original splitting charts to their identity
pullbacks identify the descended identity comparison with the module pullback unit map. -/
private theorem FppfSetSplitting.descendedPullback_identity_hom {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) :
    (s.descendedPullbackIso (𝟙 T)).hom.hom ≫
      ((s.pullback (𝟙 T)).descendedIso s
        ((fppfTopology.overMapPullbackId (Type u) T).app D)).hom.hom =
      (Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj := by
  let a : ∀ i : s.cover.I₀, s.cover.X i ⟶ (s.cover.pullback₁ (𝟙 T)).X i := fun i =>
    pullback.lift (s.cover.f i) (𝟙 _) (by simp only [Category.comp_id, Category.id_comp])
  have ha : ∀ i, a i ≫ (s.cover.pullback₁ (𝟙 T)).f i = s.cover.f i := by
    intro i
    exact pullback.lift_fst _ _ _
  have hb : ∀ i, (a i ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = s.cover.f i := by
    intro i
    change ((pullback.lift (s.cover.f i) (𝟙 _) _) ≫ pullback.snd _ _) ≫ s.cover.f i = _
    rw [pullback.lift_snd, Category.id_comp]
  exact s.descendedPullback_identity_hom_of_cover s.cover id a ha hb

/-- Forgetting quasi-coherence identifies the descended identity pullback followed
by descent of the set-sheaf unit isomorphism with the module pullback unit isomorphism. -/
private theorem FppfSetSplitting.descendedPullback_identity {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) :
    (ObjectProperty.ι _).mapIso
        (s.descendedPullbackIso (𝟙 T) ≪≫ (s.pullback (𝟙 T)).descendedIso s
          ((fppfTopology.overMapPullbackId (Type u) T).app D)) =
      (Scheme.Modules.pullbackId T).app s.descendedModule.obj := by
  apply Iso.ext
  exact (underlyingIso_trans_hom (s.descendedPullbackIso (𝟙 T))
    ((s.pullback (𝟙 T)).descendedIso s
      ((fppfTopology.overMapPullbackId (Type u) T).app D))).trans
      s.descendedPullback_identity_hom

/-- A descended pullback followed by a change to an intermediate splitting and
then descent of `e` equals the descended pullback followed directly by descent of `e`. -/
theorem FppfSetSplitting.mapped_pullback_descendedIso {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} {D' : FppfSetCarrier T'} (s : FppfSetSplitting D)
    (f : T' ⟶ T) (t : FppfSetSplitting ((fppfTopology.overMapPullback (Type u) f).obj D))
    (v : FppfSetSplitting D') (e : (fppfTopology.overMapPullback (Type u) f).obj D ≅ D') :
    (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫
      (s.pullback f).descendedIso t (Iso.refl _)) ≪≫
        (ObjectProperty.ι _).mapIso (t.descendedIso v e) =
      (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫
        (s.pullback f).descendedIso v e) := by
  rw [← CategoryTheory.Functor.mapIso_trans, Iso.trans_assoc,
    FppfSetSplitting.descendedIso_comp, Iso.refl_trans]

/-- The actual free-module pullback comparison preserves the unit constraint. -/
theorem freeFppfSetModulePullbackIso_id {T : Scheme.{u}}
    (D : FppfSetCarrier T) (hD : D.IsLocallySplit) :
    freeFppfSetModulePullbackIso D hD (𝟙 T) ≪≫
      freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) (𝟙 T)).obj D)
        D (hD.pullback (𝟙 T)) hD ((fppfTopology.overMapPullbackId (Type u) T).app D) =
      (Scheme.Modules.pullbackId T).app (freeFppfSetModule D hD) := by
  have bridge := congrArg
    (fun e => e ≪≫ freeFppfSetModuleIso
      ((fppfTopology.overMapPullback (Type u) (𝟙 T)).obj D)
      D (hD.pullback (𝟙 T)) hD ((fppfTopology.overMapPullbackId (Type u) T).app D))
    (freeFppfSetModulePullbackIso_eq_descendedIso D hD (𝟙 T))
  exact bridge.trans (((D.splitting hD).mapped_pullback_descendedIso (𝟙 T)
    (FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) (𝟙 T)).obj D)
      (hD.pullback (𝟙 T))) (D.splitting hD)
      ((fppfTopology.overMapPullbackId (Type u) T).app D)).trans
        (D.splitting hD).descendedPullback_identity)

end SHIGURE.StackQuantities
