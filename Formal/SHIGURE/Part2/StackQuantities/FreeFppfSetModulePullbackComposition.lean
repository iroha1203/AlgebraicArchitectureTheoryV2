import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackIdentities

/-! # Composition for the actual free-module pullback

The actual module comparison is determined on arbitrary pulled charts by
its original set-sheaf composition constraint and the module associator.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- Compatible readings of the direct and successive module pullback maps give
the same target reading, after inserting the inverse pullback composition map. -/
private theorem moduleComposition_readouts {T U V Y : Scheme.{u}}
    (f : V ⟶ U) (g : U ⟶ T) (q : Y ⟶ V)
    (M : T.Modules) (MG : U.Modules) (MS MR : V.Modules) (L : Y.Modules)
    (ms : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶ MS) (d : MS ⟶ MR)
    (mg : (Scheme.Modules.pullback g).obj M ⟶ MG)
    (mf : (Scheme.Modules.pullback f).obj MG ⟶ MR)
    (tR : (Scheme.Modules.pullback q).obj MR ⟶ L)
    (tS : (Scheme.Modules.pullback q).obj MS ⟶ L)
    (tG : (Scheme.Modules.pullback (q ≫ f)).obj MG ⟶ L)
    (tL : (Scheme.Modules.pullback ((q ≫ f) ≫ g)).obj M ⟶ L)
    (t : (Scheme.Modules.pullback (q ≫ (f ≫ g))).obj M ⟶ L)
    (hD : (Scheme.Modules.pullback q).map d ≫ tR = tS)
    (hS : (Scheme.Modules.pullback q).map ms ≫ tS =
      (Scheme.Modules.pullbackComp q (f ≫ g)).hom.app M ≫ t)
    (hF : (Scheme.Modules.pullback q).map mf ≫ tR =
      (Scheme.Modules.pullbackComp q f).hom.app MG ≫ tG)
    (hG : (Scheme.Modules.pullback (q ≫ f)).map mg ≫ tG =
      (Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M ≫ tL)
    (hT : (Scheme.Modules.pullbackCongr (Category.assoc q f g).symm).hom.app M ≫ tL = t) :
    (Scheme.Modules.pullback q).map (ms ≫ d) ≫ tR =
      (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map mg) ≫
          (Scheme.Modules.pullback q).map mf ≫ tR := by
  have hLeft := (triangle_postcomp (C := Y.Modules)
    ((Scheme.Modules.pullback q).map (ms ≫ d)) tR
    ((Scheme.Modules.pullback q).map ms) ((Scheme.Modules.pullback q).map d) tS
    ((Scheme.Modules.pullback q).map_comp ms d) hD).trans hS
  have hN : (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map mg) ≫
        (Scheme.Modules.pullbackComp q f).hom.app MG =
      (Scheme.Modules.pullbackComp q f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback (q ≫ f)).map mg := by
    simpa only [CategoryTheory.Functor.comp_map] using
      (Scheme.Modules.pullbackComp q f).hom.naturality mg
  have hRight := composition_readout_chase (C := Y.Modules)
    ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app M))
    ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map mg))
    ((Scheme.Modules.pullback q).map mf) tR
    ((Scheme.Modules.pullbackComp q f).hom.app MG) tG
    ((Scheme.Modules.pullbackComp q f).hom.app ((Scheme.Modules.pullback g).obj M))
    ((Scheme.Modules.pullback (q ≫ f)).map mg)
    ((Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M) tL
    ((Scheme.Modules.pullbackComp q (f ≫ g)).hom.app M)
    ((Scheme.Modules.pullbackCongr (Category.assoc q f g).symm).hom.app M) t
    hF hN hG (modulePullback_assoc_inv_hom q f g M) hT
  exact hLeft.trans hRight.symm

/-- The scheme-indexed pseudofunctor of quasi-coherent modules and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The module readout chase applies to underlying morphisms of quasi-coherent
modules, comparing direct pullback with the inverse associator followed by successive pullbacks. -/
private theorem qcModuleComposition_readouts {T U V Y : Scheme.{u}}
    (f : V ⟶ U) (g : U ⟶ T) (q : Y ⟶ V)
    (M : Q.obj (.mk (op T))) (MG : Q.obj (.mk (op U)))
    (MS MR : Q.obj (.mk (op V))) (L : Y.Modules)
    (ms : (Q.map (f ≫ g).op.toLoc).toFunctor.obj M ⟶ MS) (d : MS ⟶ MR)
    (mg : (Q.map g.op.toLoc).toFunctor.obj M ⟶ MG)
    (mf : (Q.map f.op.toLoc).toFunctor.obj MG ⟶ MR)
    (tR : (Scheme.Modules.pullback q).obj MR.obj ⟶ L)
    (tS : (Scheme.Modules.pullback q).obj MS.obj ⟶ L)
    (tG : (Scheme.Modules.pullback (q ≫ f)).obj MG.obj ⟶ L)
    (tL : (Scheme.Modules.pullback ((q ≫ f) ≫ g)).obj M.obj ⟶ L)
    (t : (Scheme.Modules.pullback (q ≫ (f ≫ g))).obj M.obj ⟶ L)
    (hD : (Scheme.Modules.pullback q).map d.hom ≫ tR = tS)
    (hS : (Scheme.Modules.pullback q).map ms.hom ≫ tS =
      (Scheme.Modules.pullbackComp q (f ≫ g)).hom.app M.obj ≫ t)
    (hF : (Scheme.Modules.pullback q).map mf.hom ≫ tR =
      (Scheme.Modules.pullbackComp q f).hom.app MG.obj ≫ tG)
    (hG : (Scheme.Modules.pullback (q ≫ f)).map mg.hom ≫ tG =
      (Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M.obj ≫ tL)
    (hT : (Scheme.Modules.pullbackCongr (Category.assoc q f g).symm).hom.app M.obj ≫ tL = t) :
    (Scheme.Modules.pullback q).map (ms.hom ≫ d.hom) ≫ tR =
      (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app M.obj) ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map mg.hom) ≫
          (Scheme.Modules.pullback q).map mf.hom ≫ tR :=
  moduleComposition_readouts f g q M.obj MG.obj MS.obj MR.obj L
    ms.hom d.hom mg.hom mf.hom tR tS tG tL t hD hS hF hG hT

/-- When the original chart leg is the projected pulled-chart leg, reading the
descended pullback equals the pullback composition map followed by the original reading. -/
private theorem FppfSetSplitting.pullback_readout_same_label {T U Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : U ⟶ T) (q : Y ⟶ U)
    (i : s.cover.I₀) (a : Y ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q)
    (b : Y ⟶ s.cover.X i) (hb : b ≫ s.cover.f i = q ≫ f)
    (he : b = a ≫ s.cover.pullbackHom f i) :
    @Eq ((Scheme.Modules.pullback q).obj
        (((Q.map f.op.toLoc).toFunctor.obj s.descendedModule).obj) ⟶
          splitFreeModule Y (s.Label i))
      ((Scheme.Modules.pullback q).map (s.descendedPullbackIso f).hom.hom ≫
        ((s.pullback f).linearTestIso q i a ha).hom)
      ((Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (q ≫ f) i b hb).hom) := by
  exact (s.descendedPullbackIso_linearTest f q i a ha).trans
    (congrArg (fun z => (Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj ≫ z.hom)
      (s.linearTestIso_congr_leg (q ≫ f) i he.symm (s.projectedLeg_comp f q i a ha) hb))

/-- For a splitting already pulled along `g`, the next pullback reading along `f`
is the composition map followed by its reading along the projected nested chart leg. -/
private theorem FppfSetSplitting.nested_readout_same_label {T U V Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (q : Y ⟶ V) (i : s.cover.I₀)
    (a : Y ⟶ ((s.cover.pullback₁ g).pullback₁ f).X i)
    (ha : a ≫ ((s.cover.pullback₁ g).pullback₁ f).f i = q)
    (c : Y ⟶ (s.pullback g).cover.X i)
    (hc : c ≫ (s.pullback g).cover.f i = q ≫ f)
    (he : c = a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) :
    @Eq ((Scheme.Modules.pullback q).obj
        (((Q.map f.op.toLoc).toFunctor.obj (s.pullback g).descendedModule).obj) ⟶
          splitFreeModule Y (s.Label i))
      ((Scheme.Modules.pullback q).map ((s.pullback g).descendedPullbackIso f).hom.hom ≫
        (((s.pullback g).pullback f).linearTestIso q i a ha).hom)
      ((Scheme.Modules.pullbackComp q f).hom.app (s.pullback g).descendedModule.obj ≫
        ((s.pullback g).linearTestIso (q ≫ f) i c hc).hom) := by
  exact (s.pullback g).pullback_readout_same_label f q i a ha c hc he

/-- On compatible direct and iterated pulled charts with the same label, descent
of the inverse set-sheaf composition comparison preserves the free-module chart reading. -/
private theorem FppfSetSplitting.cross_readout_same_label {T U V Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (q : Y ⟶ V) (i : s.cover.I₀)
    (a : Y ⟶ ((s.cover.pullback₁ g).pullback₁ f).X i)
    (b : Y ⟶ (s.cover.pullback₁ (f ≫ g)).X i)
    (ha : a ≫ ((s.cover.pullback₁ g).pullback₁ f).f i = q)
    (hb : b ≫ (s.cover.pullback₁ (f ≫ g)).f i = q)
    (hleg : b ≫ s.cover.pullbackHom (f ≫ g) i =
      (a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) ≫ s.cover.pullbackHom g i) :
    @Eq ((Scheme.Modules.pullback q).obj (s.pullback (f ≫ g)).descendedModule.obj ⟶
        splitFreeModule Y (s.Label i))
      ((Scheme.Modules.pullback q).map
          ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
            ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm).hom.hom ≫
        (((s.pullback g).pullback f).linearTestIso q i a ha).hom)
      ((s.pullback (f ≫ g)).linearTestIso q i b hb).hom := by
  let e := ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm
  have hD₀ := (s.pullback (f ≫ g)).descendedIso_linearTest
    ((s.pullback g).pullback f) e q i i b a hb ha
  have cross := s.pullbackComp_setCross f g q i a b ha hb hleg
  have mapCross : splitSetFreeModuleMap Y
      ((s.pullback (f ≫ g)).setCrossIso ((s.pullback g).pullback f) e q i i b a hb ha).hom.val =
      𝟙 (splitFreeModule Y (s.Label i)) :=
    (congrArg (fun v : splitFppfSet Y (s.Label i) ≅ splitFppfSet Y (s.Label i) =>
      splitSetFreeModuleMap Y v.hom.val) cross).trans (splitSetFreeModuleMap_id Y (s.Label i))
  exact hD₀.trans
    ((congrArg (fun μ => ((s.pullback (f ≫ g)).linearTestIso q i b hb).hom ≫ μ) mapCross).trans
      (Category.comp_id ((s.pullback (f ≫ g)).linearTestIso q i b hb).hom))

/-- On a test chart whose direct and iterated legs project to the same original
leg, direct descended pullback and successive descended pullbacks have equal linear readings. -/
private theorem FppfSetSplitting.descendedPullback_composition_local {T U V Y : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (q : Y ⟶ V) (i : s.cover.I₀)
    (a : Y ⟶ ((s.cover.pullback₁ g).pullback₁ f).X i)
    (b : Y ⟶ (s.cover.pullback₁ (f ≫ g)).X i)
    (ha : a ≫ ((s.cover.pullback₁ g).pullback₁ f).f i = q)
    (hb : b ≫ (s.cover.pullback₁ (f ≫ g)).f i = q)
    (hleg : b ≫ s.cover.pullbackHom (f ≫ g) i =
      (a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) ≫ s.cover.pullbackHom g i) :
    (Scheme.Modules.pullback q).map
        ((s.descendedPullbackIso (f ≫ g)).hom.hom ≫
          ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
            ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm).hom.hom) ≫
        (((s.pullback g).pullback f).linearTestIso q i a ha).hom =
      (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app s.descendedModule.obj) ≫
        (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullback f).map (s.descendedPullbackIso g).hom.hom) ≫
          (Scheme.Modules.pullback q).map ((s.pullback g).descendedPullbackIso f).hom.hom ≫
            (((s.pullback g).pullback f).linearTestIso q i a ha).hom := by
  let e := ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm
  let c := a ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i
  let c₀ := c ≫ s.cover.pullbackHom g i
  let b₀ := b ≫ s.cover.pullbackHom (f ≫ g) i
  have square : Scheme.Cover.pullbackHom (s.pullback g).cover f i ≫
        (s.cover.pullback₁ g).f i = ((s.cover.pullback₁ g).pullback₁ f).f i ≫ f :=
    (s.pullback g).cover.pullbackHom_map f i
  have hc : c ≫ (s.cover.pullback₁ g).f i = q ≫ f :=
    (Category.assoc a (Scheme.Cover.pullbackHom (s.pullback g).cover f i)
      ((s.cover.pullback₁ g).f i)).trans
      ((congrArg (fun m => a ≫ m) square).trans
        ((Category.assoc a (((s.cover.pullback₁ g).pullback₁ f).f i) f).symm.trans
          (congrArg (fun m => m ≫ f) ha)))
  have hc₀ : c₀ ≫ s.cover.f i = (q ≫ f) ≫ g := by
    dsimp only [c₀]
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hc]
  have hb₀ : b₀ ≫ s.cover.f i = q ≫ (f ≫ g) := by
    dsimp only [b₀]
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hb]
  have hc₀' : c₀ ≫ s.cover.f i = q ≫ (f ≫ g) := hc₀.trans (Category.assoc q f g)
  have hD := s.cross_readout_same_label f g q i a b ha hb hleg
  have hS := s.pullback_readout_same_label (f ≫ g) q i b hb b₀ hb₀ rfl
  have hF := s.nested_readout_same_label f g q i a ha c hc rfl
  have hG := s.pullback_readout_same_label g (q ≫ f) i c hc c₀ hc₀ rfl
  have hT := (s.linearTestIso_congr_base (Category.assoc q f g).symm i c₀ hc₀' hc₀).trans
    (congrArg Iso.hom (s.linearTestIso_congr_leg (q ≫ (f ≫ g)) i hleg.symm hc₀' hb₀))
  refine qcModuleComposition_readouts f g q s.descendedModule (s.pullback g).descendedModule
    (s.pullback (f ≫ g)).descendedModule ((s.pullback g).pullback f).descendedModule
    (splitFreeModule Y (s.Label i))
    (s.descendedPullbackIso (f ≫ g)).hom
    ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f) e).hom
    (s.descendedPullbackIso g).hom ((s.pullback g).descendedPullbackIso f).hom
    (((s.pullback g).pullback f).linearTestIso q i a ha).hom
    ((s.pullback (f ≫ g)).linearTestIso q i b hb).hom
    ((s.pullback g).linearTestIso (q ≫ f) i c hc).hom
    (s.linearTestIso ((q ≫ f) ≫ g) i c₀ hc₀).hom
    (s.linearTestIso (q ≫ (f ≫ g)) i b₀ hb₀).hom ?_ ?_ ?_ ?_ ?_
  · exact hD
  · exact hS
  · exact hF
  · exact hG
  · exact hT

/-- Mapping three composed arrows and then taking a fixed readout equals mapping
each arrow separately and composing with that readout. -/
private theorem map_three_postcomp {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B D L : C} {Z : E}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ L) (t : F.obj L ⟶ Z) :
    F.map (a ≫ b ≫ c) ≫ t = F.map a ≫ F.map b ≫ F.map c ≫ t := by
  simp only [Functor.map_comp, Category.assoc]

/-- Compatible chart legs on an fppf cover identify the direct descended pullback,
followed by the sheaf composition comparison, with the inverse module associator and successive pullbacks. -/
private theorem FppfSetSplitting.descendedPullback_composition_hom_of_cover {T U V : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T)
    (cover : FppfCover.{u,u} V) (idx : cover.I₀ → s.cover.I₀)
    (a : ∀ j, cover.X j ⟶ ((s.cover.pullback₁ g).pullback₁ f).X (idx j))
    (b : ∀ j, cover.X j ⟶ (s.cover.pullback₁ (f ≫ g)).X (idx j))
    (ha : ∀ j, a j ≫ ((s.cover.pullback₁ g).pullback₁ f).f (idx j) = cover.f j)
    (hb : ∀ j, b j ≫ (s.cover.pullback₁ (f ≫ g)).f (idx j) = cover.f j)
    (hleg : ∀ j, b j ≫ s.cover.pullbackHom (f ≫ g) (idx j) =
      (a j ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f (idx j)) ≫
        s.cover.pullbackHom g (idx j)) :
    (s.descendedPullbackIso (f ≫ g)).hom.hom ≫
      ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
        ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm).hom.hom =
      (Scheme.Modules.pullbackComp f g).inv.app s.descendedModule.obj ≫
        (Scheme.Modules.pullback f).map (s.descendedPullbackIso g).hom.hom ≫
          ((s.pullback g).descendedPullbackIso f).hom.hom := by
  apply moduleHom_ext_compIso cover
    (IsQuasiCoherentModule.pullback (f := f ≫ g) s.descendedModule.property)
    ((s.pullback g).pullback f).descendedModule.property
    (fun j => splitFreeModule (cover.X j) (s.Label (idx j)))
    (fun j => ((s.pullback g).pullback f).linearTestIso (cover.f j) (idx j) (a j) (ha j))
  intro j
  have hlocal := s.descendedPullback_composition_local f g (cover.f j) (idx j)
    (a j) (b j) (ha j) (hb j) (hleg j)
  exact hlocal.trans (map_three_postcomp (Scheme.Modules.pullback (cover.f j))
    ((Scheme.Modules.pullbackComp f g).inv.app s.descendedModule.obj)
    ((Scheme.Modules.pullback f).map (s.descendedPullbackIso g).hom.hom)
    ((s.pullback g).descendedPullbackIso f).hom.hom
    (((s.pullback g).pullback f).linearTestIso (cover.f j) (idx j) (a j) (ha j)).hom).symm

/-- Using the iterated pulled cover identifies the direct descended pullback and
sheaf comparison with the inverse module associator followed by the two descended pullbacks. -/
private theorem FppfSetSplitting.descendedPullback_composition_hom {T U V : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T) :
    (s.descendedPullbackIso (f ≫ g)).hom.hom ≫
      ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
        ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm).hom.hom =
      (Scheme.Modules.pullbackComp f g).inv.app s.descendedModule.obj ≫
        (Scheme.Modules.pullback f).map (s.descendedPullbackIso g).hom.hom ≫
          ((s.pullback g).descendedPullbackIso f).hom.hom := by
  let cover := (s.cover.pullback₁ g).pullback₁ f
  let k := fun i => pullbackRightPullbackFstIso g (s.cover.f i) f
  have ha : ∀ i, (𝟙 (cover.X i)) ≫ cover.f i = cover.f i := fun _ => Category.id_comp _
  have hb : ∀ i, (k i).hom ≫ (s.cover.pullback₁ (f ≫ g)).f i = cover.f i :=
    fun i => pullbackRightPullbackFstIso_hom_fst g (s.cover.f i) f
  have hleg : ∀ i, (k i).hom ≫ s.cover.pullbackHom (f ≫ g) i =
      ((𝟙 (cover.X i)) ≫ Scheme.Cover.pullbackHom (s.pullback g).cover f i) ≫
        s.cover.pullbackHom g i := by
    intro i
    rw [Category.id_comp]
    exact pullbackRightPullbackFstIso_hom_snd g (s.cover.f i) f
  exact s.descendedPullback_composition_hom_of_cover f g cover id
    (fun i => 𝟙 (cover.X i)) (fun i => (k i).hom) ha hb hleg

/-- The underlying direct descended pullback followed by the inverse set-sheaf
composition comparison equals the inverse module associator followed by the two pullback isomorphisms. -/
theorem FppfSetSplitting.descendedPullbackIso_comp_inv {T U V : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : V ⟶ U) (g : U ⟶ T) :
    (ObjectProperty.ι _).mapIso (s.descendedPullbackIso (f ≫ g) ≪≫
      (s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
        ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm) =
      ((Scheme.Modules.pullbackComp f g).app s.descendedModule.obj).symm ≪≫
        (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫
          (ObjectProperty.ι _).mapIso ((s.pullback g).descendedPullbackIso f) := by
  apply Iso.ext
  exact (underlyingIso_trans_hom (s.descendedPullbackIso (f ≫ g))
    ((s.pullback (f ≫ g)).descendedIso ((s.pullback g).pullback f)
      ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm)).trans
        (s.descendedPullback_composition_hom f g)

end SHIGURE.StackQuantities
