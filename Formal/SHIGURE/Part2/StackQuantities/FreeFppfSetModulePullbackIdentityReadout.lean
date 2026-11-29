import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackCoherence
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Local identity readout for the actual free-module pullback

The original set-sheaf constraints determine the label maps. The actual
local chart readout proves identity after arbitrary pullback to a chart.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- The pseudofunctor of quasi-coherent module sheaves supplies the descent and pullback comparisons used below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Cancel the inverse isomorphism in a unit equation to express the original arrow through its forward map. -/
private theorem inverse_unit_chase {C : Type*} [Category C] {X Y Z : C}
    (e : X ≅ Y) (a : X ⟶ Z) (b : Y ⟶ Z) (h : e.inv ≫ a ≫ 𝟙 Z = b) :
    a = e.hom ≫ b := by
  have normalized : e.inv ≫ a = b := by simpa only [Category.comp_id] using h
  apply (cancel_epi e.inv).1
  simpa only [Iso.inv_hom_id_assoc] using normalized

/-- Postcomposition carries a factorization triangle through a second triangle by associativity. -/
theorem triangle_postcomp {C : Type*} [Category C] {X Y Z W : C}
    (a : X ⟶ Z) (b : Z ⟶ W) (c : X ⟶ Y) (e : Y ⟶ Z) (d : Y ⟶ W)
    (ha : a = c ≫ e) (he : e ≫ b = d) : a ≫ b = c ≫ d := by
  rw [ha, Category.assoc, he]

/-- Precompose a commutative square along a chosen lift and replace its composite by the specified arrow. -/
private theorem lift_commSq {C : Type*} [Category C] {A B D X Y : C}
    (a : A ⟶ B) (p : B ⟶ D) (r : D ⟶ Y) (u : B ⟶ X) (f : X ⟶ Y) (q : A ⟶ X)
    (square : p ≫ r = u ≫ f) (ha : a ≫ u = q) : (a ≫ p) ≫ r = q ≫ f := by
  rw [Category.assoc, square, ← Category.assoc, ha]

/-- A square of forward isomorphisms also commutes along the inverse top and right edges. -/
private theorem iso_square_reverse {C : Type*} [Category C] {A B X Y : C}
    (e : A ≅ B) (f : A ≅ X) (g : B ≅ Y) (h : X ≅ Y)
    (w : e.hom ≫ g.hom = f.hom ≫ h.hom) : e.inv ≫ f.hom = g.hom ≫ h.inv := by
  apply (cancel_epi e.hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, w, Category.assoc,
    h.hom_inv_id, Category.comp_id]

/-- Two arrows have the same local readout when both factor through the prescribed unit triangle. -/
private theorem unit_readout_chase {C : Type*} [Category C] {A B D E L : C}
    (a : A ⟶ B) (b : B ⟶ D) (t : D ⟶ L) (r : B ⟶ L)
    (c : A ⟶ E) (t' : E ⟶ L) (v : A ⟶ D)
    (hb : b ≫ t = r) (ha : a ≫ r = c ≫ t') (hv : v ≫ t = c ≫ t') :
    (a ≫ b) ≫ t = v ≫ t := by
  calc
    _ = a ≫ r := by rw [Category.assoc, hb]
    _ = c ≫ t' := ha
    _ = v ≫ t := hv.symm

/-- Combine the two pullback readout squares and their transport comparison to identify the composite readout. -/
theorem composition_readout_chase {C : Type*} [Category C]
    {A B D E L U V W Z : C}
    (p : A ⟶ B) (mG : B ⟶ D) (mF : D ⟶ E) (tR : E ⟶ L)
    (cF : D ⟶ V) (tG : V ⟶ L) (cF' : B ⟶ U) (gMap : U ⟶ V)
    (cG : U ⟶ W) (tL : W ⟶ L) (c : A ⟶ Z) (transport : Z ⟶ W) (t : Z ⟶ L)
    (hF : mF ≫ tR = cF ≫ tG) (hN : mG ≫ cF = cF' ≫ gMap)
    (hG : gMap ≫ tG = cG ≫ tL) (hA : p ≫ cF' ≫ cG = c ≫ transport)
    (hT : transport ≫ tL = t) :
    p ≫ mG ≫ mF ≫ tR = c ≫ t := by
  calc
    _ = p ≫ mG ≫ cF ≫ tG := by rw [hF]
    _ = p ≫ cF' ≫ gMap ≫ tG := by
      rw [← Category.assoc mG, hN, Category.assoc]
    _ = p ≫ cF' ≫ cG ≫ tL := by rw [hG]
    _ = c ≫ transport ≫ tL := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ tL) hA
    _ = c ≫ t := by rw [hT]

/-- Maps of quasi-coherent module sheaves are equal when their pullbacks agree on an fppf cover. -/
theorem moduleHom_ext {T : Scheme.{u}} (cover : FppfCover.{u,u} T)
    {M N : T.Modules} (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    {a b : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.pullback (cover.f i)).map a =
      (Scheme.Modules.pullback (cover.f i)).map b) : a = b := by
  let M' : Q.obj (.mk (op T)) := ⟨M, qcM⟩
  let N' : Q.obj (.mk (op T)) := ⟨N, qcN⟩
  have equal : (ObjectProperty.homMk a : M' ⟶ N') = ObjectProperty.homMk b := by
    apply fppfModule_hom_ext cover
    intro i
    apply ObjectProperty.hom_ext
    exact h i
  exact congrArg (fun m : M' ⟶ N' => m.hom) equal

/-- Equality on an fppf cover can be checked after postcomposing with the chosen local target isomorphisms. -/
theorem moduleHom_ext_compIso {T : Scheme.{u}} (cover : FppfCover.{u,u} T)
    {M N : T.Modules} (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    {a b : M ⟶ N} (L : ∀ i, (cover.X i).Modules)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj N ≅ L i)
    (h : ∀ i, (Scheme.Modules.pullback (cover.f i)).map a ≫ (e i).hom =
      (Scheme.Modules.pullback (cover.f i)).map b ≫ (e i).hom) : a = b :=
  moduleHom_ext cover qcM qcN (fun i => (cancel_mono (e i).hom).1 (h i))

/-- Forgetting quasi-coherence sends a composite isomorphism to the composite of its underlying module maps. -/
theorem underlyingIso_trans_hom {T : Scheme.{u}}
    {M N P : Q.obj (.mk (op T))} (a : M ≅ N) (b : N ≅ P) :
    ((ObjectProperty.ι _).mapIso (a ≪≫ b)).hom = a.hom.hom ≫ b.hom.hom := rfl

/-- The module pullback unit and the comparison for a test followed by the identity give the same chart readout. -/
private theorem FppfSetSplitting.linearTestIso_unit {T Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (b : Y ⟶ s.cover.X i) (hb : b ≫ s.cover.f i = q)
    (hb' : b ≫ s.cover.f i = q ≫ 𝟙 T) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj) ≫
        (s.linearTestIso q i b hb).hom =
      (Scheme.Modules.pullbackComp q (𝟙 T)).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (q ≫ 𝟙 T) i b hb').hom := by
  rw [modulePullback_mapId_hom, Category.assoc,
    s.linearTestIso_congr_base (Category.comp_id q) i b hb' hb]

/-- Pulling back the set-sheaf unit factors through the composition comparison and transport along the right-unit equality. -/
private theorem setPullback_mapId_hom {T Y : Scheme.{u}} (q : Y ⟶ T)
    (D : FppfSetCarrier T) :
    (fppfTopology.overMapPullback (Type u) q).map
        ((fppfTopology.overMapPullbackId (Type u) T).hom.app D) =
      (fppfTopology.overMapPullbackComp (Type u) q (𝟙 T)).hom.app D ≫
        (fppfTopology.overMapPullbackCongr (Type u) (Category.comp_id q)).hom.app D := by
  have h := congrArg (fun η => η.app D)
    (GrothendieckTopology.overMapPullback_comp_id (J := fppfTopology) (A := Type u) q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  exact inverse_unit_chase ((fppfTopology.overMapPullbackComp (Type u) q (𝟙 T)).app D)
    ((fppfTopology.overMapPullback (Type u) q).map
      ((fppfTopology.overMapPullbackId (Type u) T).hom.app D))
    ((fppfTopology.overMapPullbackCongr (Type u) (Category.comp_id q)).hom.app D) h

/-- The inverse inner set-sheaf pullback comparison combines with two outer comparisons to give the other parenthesization. -/
private theorem setPullback_assoc_inv_hom {T U V W : Scheme.{u}}
    (q : W ⟶ V) (f : V ⟶ U) (g : U ⟶ T) (D : FppfSetCarrier T) :
    (fppfTopology.overMapPullback (Type u) q).map
        ((fppfTopology.overMapPullbackComp (Type u) f g).inv.app D) ≫
      (fppfTopology.overMapPullbackComp (Type u) q f).hom.app
        ((fppfTopology.overMapPullback (Type u) g).obj D) ≫
      (fppfTopology.overMapPullbackComp (Type u) (q ≫ f) g).hom.app D =
    (fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).hom.app D ≫
      (fppfTopology.overMapPullbackCongr (Type u) (Category.assoc q f g).symm).hom.app D := by
  have h := congrArg (fun η => η.app D)
    (GrothendieckTopology.overMapPullback_assoc (J := fppfTopology) (A := Type u) q f g)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp (obj := FppfSetCarrier W)] at h
  apply (cancel_epi ((fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).inv.app D)).1
  rw [← Category.assoc _ ((fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).hom.app D),
    Iso.inv_hom_id_app, Category.id_comp]
  exact h

/-- The pulled splitting reads a test through the set-sheaf composition comparison and the original covering leg. -/
private theorem FppfSetSplitting.pullback_onTest_hom {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T)
    {Y : Scheme.{u}} (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    ((s.pullback f).onTest q i a ha).hom =
      ((fppfTopology.overMapPullbackComp (Type u) q f).app D).hom ≫
        (s.onTest (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
          (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])).hom := by
  apply Sheaf.hom_ext
  exact s.pullback_onTest f q i a ha

/-- Transport by the set-sheaf pullback unit identifies the original chart readout with that of the identity-pulled splitting. -/
private theorem FppfSetSplitting.pullbackId_onTest {T Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ (𝟙 T)).X i)
    (ha : a ≫ (s.cover.pullback₁ (𝟙 T)).f i = q)
    (hb : (a ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = q) :
    (fppfTopology.overMapPullback (Type u) q).map
        ((fppfTopology.overMapPullbackId (Type u) T).hom.app D) ≫
      (s.onTest q i (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom =
        ((s.pullback (𝟙 T)).onTest q i a ha).hom := by
  have hc : (a ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = q ≫ 𝟙 T := by
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha]
  have transport :
      (fppfTopology.overMapPullbackCongr (Type u) (Category.comp_id q)).hom.app D ≫
        (s.onTest q i (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom =
      (s.onTest (q ≫ 𝟙 T) i (a ≫ s.cover.pullbackHom (𝟙 T) i) hc).hom :=
    s.onTest_congr_base (Category.comp_id q) i (a ≫ s.cover.pullbackHom (𝟙 T) i) hc hb
  exact (triangle_postcomp _ _ _ _ _ (setPullback_mapId_hom q D) transport).trans
    (s.pullback_onTest_hom (𝟙 T) q i a ha).symm

/-- The label comparison between the identity-pulled splitting and its original splitting is the identity set-sheaf isomorphism. -/
private theorem FppfSetSplitting.pullbackId_setCross {T Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ (𝟙 T)).X i)
    (ha : a ≫ (s.cover.pullback₁ (𝟙 T)).f i = q)
    (hb : (a ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = q) :
    (s.pullback (𝟙 T)).setCrossIso s
        ((fppfTopology.overMapPullbackId (Type u) T).app D) q i i a
          (a ≫ s.cover.pullbackHom (𝟙 T) i) ha hb =
      Iso.refl (splitFppfSet Y (s.Label i)) := by
  apply Iso.ext
  change ((s.pullback (𝟙 T)).onTest q i a ha).inv ≫
    (fppfTopology.overMapPullback (Type u) q).map
      ((fppfTopology.overMapPullbackId (Type u) T).hom.app D) ≫
    (s.onTest q i (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom = 𝟙 _
  rw [s.pullbackId_onTest q i a ha hb]
  exact ((s.pullback (𝟙 T)).onTest q i a ha).inv_hom_id

/-- Transport along a reversed equality of scheme maps is the inverse of transport along the original equality. -/
private theorem modulePullbackCongr_symm_hom {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h.symm).hom.app M =
      (Scheme.Modules.pullbackCongr h).inv.app M := by
  subst g
  rfl

/-- The inverse inner module pullback comparison and two outer comparisons equal the alternative associativity route. -/
theorem modulePullback_assoc_inv_hom {T U V W : Scheme.{u}}
    (q : W ⟶ V) (f : V ⟶ U) (g : U ⟶ T) (M : T.Modules) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (Scheme.Modules.pullbackComp q f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
          (Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M =
      (Scheme.Modules.pullbackComp q (f ≫ g)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc q f g).symm).hom.app M := by
  let A := (Scheme.Modules.pullback q).mapIso ((Scheme.Modules.pullbackComp f g).app M)
  let B := (Scheme.Modules.pullbackComp q f).app ((Scheme.Modules.pullback g).obj M) ≪≫
    (Scheme.Modules.pullbackComp (q ≫ f) g).app M
  let C := (Scheme.Modules.pullbackComp q (f ≫ g)).app M
  let E := (Scheme.Modules.pullbackCongr (Category.assoc q f g)).app M
  have h : A.hom ≫ C.hom = B.hom ≫ E.hom := modulePullback_assoc_hom q f g M
  exact (iso_square_reverse A B C E h).trans
    (congrArg (fun m => C.hom ≫ m) (modulePullbackCongr_symm_hom (Category.assoc q f g) M).symm)

/-- Matching covering legs identify the nested and direct splitting readouts through the inverse set-sheaf pullback comparison. -/
private theorem FppfSetSplitting.pullbackComp_onTest {T U V Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (q : Y ⟶ V) (i : s.cover.I₀)
    (a : Y ⟶ ((s.cover.pullback₁ g).pullback₁ f).X i)
    (b : Y ⟶ (s.cover.pullback₁ (f ≫ g)).X i)
    (ha : a ≫ ((s.cover.pullback₁ g).pullback₁ f).f i = q)
    (hb : b ≫ (s.cover.pullback₁ (f ≫ g)).f i = q)
    (hleg : b ≫ s.cover.pullbackHom (f ≫ g) i =
      (a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) ≫ s.cover.pullbackHom g i) :
    (fppfTopology.overMapPullback (Type u) q).map
        ((fppfTopology.overMapPullbackComp (Type u) f g).inv.app D) ≫
      (((s.pullback g).pullback f).onTest q i a ha).hom =
        ((s.pullback (f ≫ g)).onTest q i b hb).hom := by
  let c := a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i
  let c₀ := c ≫ s.cover.pullbackHom g i
  let b₀ := b ≫ s.cover.pullbackHom (f ≫ g) i
  have hc : c ≫ (s.cover.pullback₁ g).f i = q ≫ f := by
    exact lift_commSq a (Scheme.Cover.pullbackHom (s.pullback g).cover f i)
      ((s.cover.pullback₁ g).f i) (((s.cover.pullback₁ g).pullback₁ f).f i) f q
      ((s.pullback g).cover.pullbackHom_map f i) ha
  have hc₀ : c₀ ≫ s.cover.f i = (q ≫ f) ≫ g := by
    dsimp only [c₀]
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hc]
  have hb₀ : b₀ ≫ s.cover.f i = q ≫ (f ≫ g) := by
    dsimp only [b₀]
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hb]
  have hc₀' : c₀ ≫ s.cover.f i = q ≫ (f ≫ g) := hc₀.trans (Category.assoc q f g)
  calc
    _ = (fppfTopology.overMapPullback (Type u) q).map
          ((fppfTopology.overMapPullbackComp (Type u) f g).inv.app D) ≫
        (fppfTopology.overMapPullbackComp (Type u) q f).hom.app
          ((fppfTopology.overMapPullback (Type u) g).obj D) ≫
        (fppfTopology.overMapPullbackComp (Type u) (q ≫ f) g).hom.app D ≫
        (s.onTest ((q ≫ f) ≫ g) i c₀ hc₀).hom := by
      rw [(s.pullback g).pullback_onTest_hom f q i a ha,
        s.pullback_onTest_hom g (q ≫ f) i c hc]
      rfl
    _ = (fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).hom.app D ≫
        (fppfTopology.overMapPullbackCongr (Type u) (Category.assoc q f g).symm).hom.app D ≫
        (s.onTest ((q ≫ f) ≫ g) i c₀ hc₀).hom := by
      simpa only [Category.assoc (obj := FppfSetCarrier Y)] using congrArg
        (fun m => m ≫ (s.onTest ((q ≫ f) ≫ g) i c₀ hc₀).hom)
        (setPullback_assoc_inv_hom q f g D)
    _ = (fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).hom.app D ≫
        (s.onTest (q ≫ (f ≫ g)) i b₀ hb₀).hom := by
      have transport :
          (fppfTopology.overMapPullbackCongr (Type u) (Category.assoc q f g).symm).hom.app D ≫
            (s.onTest ((q ≫ f) ≫ g) i c₀ hc₀).hom =
          (s.onTest (q ≫ (f ≫ g)) i c₀ hc₀').hom :=
        s.onTest_congr_base (Category.assoc q f g).symm i c₀ hc₀' hc₀
      have leg : s.onTest (q ≫ (f ≫ g)) i c₀ hc₀' = s.onTest (q ≫ (f ≫ g)) i b₀ hb₀ :=
        s.onTest_congr_leg (q ≫ (f ≫ g)) i hleg.symm hc₀' hb₀
      exact congrArg (fun m => (fppfTopology.overMapPullbackComp (Type u) q (f ≫ g)).hom.app D ≫ m)
        (transport.trans (congrArg Iso.hom leg))
    _ = _ := (s.pullback_onTest_hom (f ≫ g) q i b hb).symm

/-- For matching covering legs, the direct-to-nested label comparison induced by pullback composition is the identity. -/
theorem FppfSetSplitting.pullbackComp_setCross {T U V Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (q : Y ⟶ V) (i : s.cover.I₀)
    (a : Y ⟶ ((s.cover.pullback₁ g).pullback₁ f).X i)
    (b : Y ⟶ (s.cover.pullback₁ (f ≫ g)).X i)
    (ha : a ≫ ((s.cover.pullback₁ g).pullback₁ f).f i = q)
    (hb : b ≫ (s.cover.pullback₁ (f ≫ g)).f i = q)
    (hleg : b ≫ s.cover.pullbackHom (f ≫ g) i =
      (a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) ≫ s.cover.pullbackHom g i) :
    (s.pullback (f ≫ g)).setCrossIso ((s.pullback g).pullback f)
        ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm q i i b a hb ha =
      Iso.refl (splitFppfSet Y (s.Label i)) := by
  apply Iso.ext
  change ((s.pullback (f ≫ g)).onTest q i b hb).inv ≫
    (fppfTopology.overMapPullback (Type u) q).map
      ((fppfTopology.overMapPullbackComp (Type u) f g).inv.app D) ≫
    (((s.pullback g).pullback f).onTest q i a ha).hom = 𝟙 _
  rw [s.pullbackComp_onTest f g q i a b ha hb hleg]
  exact ((s.pullback (f ≫ g)).onTest q i b hb).inv_hom_id

/-- After a chart readout, identity pullback followed by the descended set-unit comparison agrees with the module pullback unit. -/
private theorem FppfSetSplitting.descendedPullback_identity_local {T Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ (𝟙 T)).X i)
    (ha : a ≫ (s.cover.pullback₁ (𝟙 T)).f i = q)
    (hb : (a ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = q) :
    (Scheme.Modules.pullback q).map
        ((s.descendedPullbackIso (𝟙 T)).hom.hom ≫
          ((s.pullback (𝟙 T)).descendedIso s
            ((fppfTopology.overMapPullbackId (Type u) T).app D)).hom.hom) ≫
        (s.linearTestIso q i (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom =
      (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj) ≫
        (s.linearTestIso q i (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom := by
  let e := (fppfTopology.overMapPullbackId (Type u) T).app D
  generalize hm : (s.descendedPullbackIso (𝟙 T)).hom.hom = m
  generalize hd : ((s.pullback (𝟙 T)).descendedIso s e).hom.hom = d
  let b := a ≫ s.cover.pullbackHom (𝟙 T) i
  have hb' : b ≫ s.cover.f i = q ≫ 𝟙 T := hb.trans (Category.comp_id q).symm
  have cross : (s.pullback (𝟙 T)).setCrossIso s e q i i a b ha hb =
      Iso.refl (splitFppfSet Y (s.Label i)) :=
    s.pullbackId_setCross q i a ha hb
  have hD₀ := (s.pullback (𝟙 T)).descendedIso_linearTest s e q i i a b ha hb
  have hD₁ := (congrArg (fun μ => (Scheme.Modules.pullback q).map μ ≫
    (s.linearTestIso q i b hb).hom) hd).symm.trans hD₀
  have mapCross : splitSetFreeModuleMap Y
        ((s.pullback (𝟙 T)).setCrossIso s e q i i a b ha hb).hom.val =
      𝟙 (splitFreeModule Y (s.Label i)) :=
    (congrArg (fun v : splitFppfSet Y (s.Label i) ≅
        splitFppfSet Y (s.Label i) => splitSetFreeModuleMap Y v.hom.val)
      cross).trans (splitSetFreeModuleMap_id Y (s.Label i))
  have hD := hD₁.trans ((congrArg (fun μ =>
    ((s.pullback (𝟙 T)).linearTestIso q i a ha).hom ≫ μ) mapCross).trans
      (Category.comp_id ((s.pullback (𝟙 T)).linearTestIso q i a ha).hom))
  have hPB₀ := s.descendedPullbackIso_linearTest (𝟙 T) q i a ha
  have hPB := (congrArg (fun μ => (Scheme.Modules.pullback q).map μ ≫
    ((s.pullback (𝟙 T)).linearTestIso q i a ha).hom) hm).symm.trans hPB₀
  have hUnit := s.linearTestIso_unit q i b hb hb'
  generalize ht : (s.linearTestIso q i b hb).hom = t at hD hUnit ⊢
  generalize hr : ((s.pullback (𝟙 T)).linearTestIso q i a ha).hom = r at hD hPB
  generalize ht' : (s.linearTestIso (q ≫ 𝟙 T) i b hb').hom = t' at hPB hUnit
  generalize hc : (Scheme.Modules.pullbackComp q (𝟙 T)).hom.app s.descendedModule.obj = c at hPB hUnit
  generalize hv : (Scheme.Modules.pullback q).map
    ((Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj) = v at hUnit ⊢
  exact (congrArg (fun μ => μ ≫ t) ((Scheme.Modules.pullback q).map_comp m d)).trans
    (unit_readout_chase (C := Y.Modules) _ _ t r c t' v hD hPB hUnit)

/-- Cancel the chart readout to identify the local module maps from identity pullback and the canonical unit. -/
theorem FppfSetSplitting.descendedPullback_identity_local_hom {T Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ (𝟙 T)).X i)
    (ha : a ≫ (s.cover.pullback₁ (𝟙 T)).f i = q)
    (hb : (a ≫ s.cover.pullbackHom (𝟙 T) i) ≫ s.cover.f i = q) :
    (Scheme.Modules.pullback q).map
        ((s.descendedPullbackIso (𝟙 T)).hom.hom ≫
          ((s.pullback (𝟙 T)).descendedIso s
            ((fppfTopology.overMapPullbackId (Type u) T).app D)).hom.hom) =
      (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackId T).hom.app s.descendedModule.obj) := by
  exact (cancel_mono (s.linearTestIso q i
    (a ≫ s.cover.pullbackHom (𝟙 T) i) hb).hom).1
      (s.descendedPullback_identity_local q i a ha hb)


end SHIGURE.StackQuantities
