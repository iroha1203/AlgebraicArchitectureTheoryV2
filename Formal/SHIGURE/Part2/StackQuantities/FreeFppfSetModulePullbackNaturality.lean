import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackCoherence

/-! # Local naturality of free modules on locally split fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- The pseudofunctor of quasi-coherent module sheaves supplies the descent and pullback comparisons used below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Forgetting quasi-coherence after pulling back a morphism gives its ordinary module-sheaf pullback. -/
private theorem qcPullbackMap_ι {T U : Scheme.{u}} (f : U ⟶ T)
    {M N : Q.obj (.mk (op T))} (m : M ⟶ N) :
    (ObjectProperty.ι _).map ((Q.map f.op.toLoc).toFunctor.map m) =
      (Scheme.Modules.pullback f).map ((ObjectProperty.ι _).map m) := rfl

/-- Forgetting quasi-coherence commutes with pulling back an isomorphism, including its inverse. -/
private theorem qcPullbackMapIso_ι {T U : Scheme.{u}} (f : U ⟶ T)
    {M N : Q.obj (.mk (op T))} (e : M ≅ N) :
    (ObjectProperty.ι _).mapIso ((Q.map f.op.toLoc).toFunctor.mapIso e) =
      (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso e) := rfl

/-- A categorical diagram chase with opaque local arrows. All local
identities are discharged by the generated chart comparisons at use sites. -/
private theorem pullback_square_chase {C : Type*} [Category C]
    {P Q R S V W X Y : C}
    (a : P ⟶ Q) (b : Q ⟶ R) (c : P ⟶ S) (d : S ⟶ R)
    (r : R ≅ V) (s : S ⟶ Y) (u : Q ⟶ W) (v : P ⟶ X)
    (α : X ⟶ W) (t : W ⟶ V) (l : X ⟶ Y) (k k' : Y ⟶ V)
    (hb : b ≫ r.hom = u ≫ t) (hd : d ≫ r.hom = s ≫ k')
    (ha : a ≫ u = v ≫ α) (ht : α ≫ t = l ≫ k)
    (hc : c ≫ s = v ≫ l) (hk : k' = k) : a ≫ b = c ≫ d := by
  apply (cancel_mono r.hom).1
  rw [Category.assoc, hb, ← Category.assoc a u, ha, Category.assoc, ht,
    ← Category.assoc v l, ← hc, Category.assoc, ← hk, ← hd, ← Category.assoc]

/-- Two successive functors send the forward map of a composite isomorphism to the composite of the two mapped forward maps. -/
private theorem functor_comp_map_iso_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {X Y Z : C} (a : X ≅ Y) (b : Y ≅ Z) :
    G.map (F.map (a ≪≫ b).hom) = G.map (F.map a.hom) ≫ G.map (F.map b.hom) := by
  rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- The split-set pullback comparison acts as the identity on the underlying locally constant presheaf. -/
private theorem splitSetPB_hom_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).hom.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- The inverse split-set pullback comparison also acts as the identity on the underlying presheaf. -/
private theorem splitSetPB_inv_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).inv.val = 𝟙 (splitSetPresheaf T' X) := rfl



/-- Pulling back both splittings preserves their label comparison after composing the test and covering legs with the base map. -/
theorem FppfSetSplitting.pullback_setCross {T T' : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') (f : T' ⟶ T) {Y : Scheme.{u}} (q : Y ⟶ T')
    (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (b : Y ⟶ (t.cover.pullback₁ f).X j)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (hb : b ≫ (t.cover.pullback₁ f).f j = q) :
    ((s.pullback f).setCrossIso (t.pullback f)
      ((fppfTopology.overMapPullback (Type u) f).mapIso e) q i j a b ha hb).hom.val =
      (s.setCrossIso t e (q ≫ f) i j (a ≫ s.cover.pullbackHom f i)
        (b ≫ t.cover.pullbackHom f j)
        (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])
        (by rw [Category.assoc, t.cover.pullbackHom_map, ← Category.assoc, hb])).hom.val := by
  ext Z x
  dsimp [FppfSetSplitting.setCrossIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.pullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_val_app,
    splitSetPB_hom_val, splitSetPB_inv_val,
    CategoryTheory.Functor.sheafPushforwardContinuous_obj_val_map,
    ← FunctorToTypes.map_comp_apply, ← op_comp]
  rfl


/-- An isomorphism square of quasi-coherent modules commutes if its underlying module maps commute after an fppf cover. -/
private theorem qcPullbackIso_square_of_local {T T' : Scheme.{u}} (f : T' ⟶ T)
    (cover : FppfCover.{u,u} T') {M N : Q.obj (.mk (op T))}
    {M' N' : Q.obj (.mk (op T'))} (a : M ≅ N)
    (b : (Q.map f.op.toLoc).toFunctor.obj N ≅ N')
    (c : (Q.map f.op.toLoc).toFunctor.obj M ≅ M') (d : M' ≅ N')
    (h : ∀ i, (Scheme.Modules.pullback (cover.f i)).map
        ((Scheme.Modules.pullback f).map a.hom.hom) ≫
        (Scheme.Modules.pullback (cover.f i)).map b.hom.hom =
      (Scheme.Modules.pullback (cover.f i)).map c.hom.hom ≫
        (Scheme.Modules.pullback (cover.f i)).map d.hom.hom) :
    (Q.map f.op.toLoc).toFunctor.mapIso a ≪≫ b = c ≪≫ d := by
  apply Iso.ext
  apply fppfModule_hom_ext cover
  intro i
  apply ObjectProperty.hom_ext
  have hmapL := functor_comp_map_iso_comp
    (Q.map (cover.f i).op.toLoc).toFunctor (ObjectProperty.ι _)
    ((Q.map f.op.toLoc).toFunctor.mapIso a) b
  have hmapR := functor_comp_map_iso_comp
    (Q.map (cover.f i).op.toLoc).toFunctor (ObjectProperty.ι _) c d
  conv_rhs at hmapL =>
    rw [qcPullbackMap_ι (cover.f i), qcPullbackMap_ι (cover.f i)]
    simp only [CategoryTheory.Functor.mapIso_hom]
    rw [qcPullbackMap_ι f]
  conv_rhs at hmapR =>
    rw [qcPullbackMap_ι (cover.f i), qcPullbackMap_ι (cover.f i)]
  exact hmapL.trans ((h i).trans hmapR.symm)


/-- Nested pullback of a module map commutes with the comparison from nested to composite pullback. -/
private theorem modulePullbackComp_naturality {T T' Y : Scheme.{u}}
    (q : Y ⟶ T') (f : T' ⟶ T) {M N : T.Modules} (m : M ⟶ N) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map m) ≫
      (Scheme.Modules.pullbackComp q f).hom.app N =
    (Scheme.Modules.pullbackComp q f).hom.app M ≫
      (Scheme.Modules.pullback (q ≫ f)).map m := by
  simpa only [CategoryTheory.Functor.comp_map] using
    (Scheme.Modules.pullbackComp q f).hom.naturality m

/-- On a test admitting both covering legs, pullback of the descended set comparison commutes with the descended module pullback comparisons. -/
theorem FppfSetSplitting.descendedIso_pullback_local
    {T T' : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D')
    (f : T' ⟶ T) {Y : Scheme.{u}} (q : Y ⟶ T')
    (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (b : Y ⟶ (t.cover.pullback₁ f).X j)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (hb : b ≫ (t.cover.pullback₁ f).f j = q) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map
        (s.descendedIso t e).hom.hom) ≫
      (Scheme.Modules.pullback q).map (t.descendedPullbackIso f).hom.hom =
    (Scheme.Modules.pullback q).map (s.descendedPullbackIso f).hom.hom ≫
      (Scheme.Modules.pullback q).map ((s.pullback f).descendedIso (t.pullback f)
        ((fppfTopology.overMapPullback (Type u) f).mapIso e)).hom.hom := by
  have ha' : (a ≫ s.cover.pullbackHom f i) ≫ s.cover.f i = q ≫ f := by
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha]
  have hb' : (b ≫ t.cover.pullbackHom f j) ≫ t.cover.f j = q ≫ f := by
    rw [Category.assoc, t.cover.pullbackHom_map, ← Category.assoc, hb]
  have htPB := t.descendedPullbackIso_linearTest f q j b hb
  have hsPB := s.descendedPullbackIso_linearTest f q i a ha
  have hOrig := s.descendedIso_linearTest t e (q ≫ f) i j
    (a ≫ s.cover.pullbackHom f i) (b ≫ t.cover.pullbackHom f j) ha' hb'
  have hPulled := (s.pullback f).descendedIso_linearTest (t.pullback f)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e) q i j a b ha hb
  have hn := modulePullbackComp_naturality q f (s.descendedIso t e).hom.hom
  have hk := congrArg (splitSetFreeModuleMap _) (s.pullback_setCross t e f q i j a b ha hb)
  generalize hα : (s.descendedIso t e).hom = α at hOrig hn ⊢
  generalize hβ : (t.descendedPullbackIso f).hom = β at htPB ⊢
  generalize hγ : (s.descendedPullbackIso f).hom = γ at hsPB ⊢
  generalize hδ : ((s.pullback f).descendedIso (t.pullback f)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e)).hom = δ at hPulled ⊢
  generalize hρ : (t.pullback f).linearTestIso q j b hb = ρ at htPB hPulled
  generalize hσ : (s.pullback f).linearTestIso q i a ha = σ at hsPB hPulled
  generalize hτ : t.linearTestIso (q ≫ f) j (b ≫ t.cover.pullbackHom f j) hb' = τ at htPB hOrig
  generalize hυ : s.linearTestIso (q ≫ f) i (a ≫ s.cover.pullbackHom f i) ha' = υ at hsPB hOrig
  generalize hu : (Scheme.Modules.pullbackComp q f).hom.app t.descendedModule.obj = u at htPB hn
  generalize hv : (Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj = v at hsPB hn
  generalize hk₀ : splitSetFreeModuleMap _ (s.setCrossIso t e (q ≫ f) i j
    (a ≫ s.cover.pullbackHom f i) (b ≫ t.cover.pullbackHom f j) ha' hb').hom.val = k at hOrig hk
  generalize hk₁ : splitSetFreeModuleMap _ ((s.pullback f).setCrossIso (t.pullback f)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e) q i j a b ha hb).hom.val = k' at hPulled hk
  exact pullback_square_chase
    ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map α.hom))
    ((Scheme.Modules.pullback q).map β.hom)
    ((Scheme.Modules.pullback q).map γ.hom)
    ((Scheme.Modules.pullback q).map δ.hom) ρ σ.hom u v
    ((Scheme.Modules.pullback (q ≫ f)).map α.hom) τ.hom υ.hom k k'
    htPB hPulled hn hOrig hsPB hk

end SHIGURE.StackQuantities
