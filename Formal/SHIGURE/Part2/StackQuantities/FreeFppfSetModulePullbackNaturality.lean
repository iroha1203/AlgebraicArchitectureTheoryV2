import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackCoherence

/-! # Local naturality of free modules on locally split fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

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
        (s.projectedLeg_comp f q i a ha)
        (t.projectedLeg_comp f q j b hb)).hom.val := by
  ext Z x
  dsimp [FppfSetSplitting.setCrossIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.pullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_val_app,
    splitSetPB_hom_val, splitSetPB_inv_val,
    CategoryTheory.Functor.sheafPushforwardContinuous_obj_val_map,
    ← FunctorToTypes.map_comp_apply, ← op_comp]
  rfl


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
  have htPB := t.descendedPullbackIso_linearTest f q j b hb
  have hsPB := s.descendedPullbackIso_linearTest f q i a ha
  have hOrig := s.descendedIso_linearTest t e (q ≫ f) i j
    (a ≫ s.cover.pullbackHom f i) (b ≫ t.cover.pullbackHom f j)
    (s.projectedLeg_comp f q i a ha) (t.projectedLeg_comp f q j b hb)
  have hPulled := (s.pullback f).descendedIso_linearTest (t.pullback f)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e) q i j a b ha hb
  have hn := modulePullbackComp_naturality q f (s.descendedIso t e).hom.hom
  have hk := congrArg (splitSetFreeModuleMap _) (s.pullback_setCross t e f q i j a b ha hb)
  exact pullback_square_chase _ _ _ _ ((t.pullback f).linearTestIso q j b hb)
    _ _ _ _ _ _ _ _ htPB hPulled hn hOrig hsPB hk

end SHIGURE.StackQuantities
