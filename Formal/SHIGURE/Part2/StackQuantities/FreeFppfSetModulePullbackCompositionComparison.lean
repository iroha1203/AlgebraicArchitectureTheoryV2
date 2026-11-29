import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackComposition
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackNaturalityComparison

/-! # Composition for the canonical descended free-module comparison -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent modules and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- After any isomorphism into the source descended module, descent to a target
splitting factors through another target splitting and its identity-induced change of splitting. -/
private theorem mapped_descendedIso_postcomposition {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D)
    (t v : FppfSetSplitting D') (e : D ≅ D')
    {M : Q.obj (.mk (op T))} (a : M ≅ s.descendedModule) :
    (ObjectProperty.ι _).mapIso (a ≪≫ s.descendedIso v e) =
      (ObjectProperty.ι _).mapIso (a ≪≫ s.descendedIso t e) ≪≫
        (ObjectProperty.ι _).mapIso (t.descendedIso v (Iso.refl D')) := by
  symm
  rw [← CategoryTheory.Functor.mapIso_trans, Iso.trans_assoc,
    FppfSetSplitting.descendedIso_comp, Iso.trans_refl]

/-- Pulling back a change of splitting and then comparing to a fixed target
splitting equals pulling back the original splitting and comparing directly to that target. -/
private theorem FppfSetSplitting.mapped_pullback_changeSplitting {T U : Scheme.{u}}
    {D : FppfSetCarrier T} (s t : FppfSetSplitting D) (f : U ⟶ T)
    (v : FppfSetSplitting ((fppfTopology.overMapPullback (Type u) f).obj D)) :
    (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedIso t (Iso.refl D))) ≪≫
      (ObjectProperty.ι _).mapIso (t.descendedPullbackIso f ≪≫
        (t.pullback f).descendedIso v (Iso.refl _)) =
      (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫
        (s.pullback f).descendedIso v (Iso.refl _)) := by
  have hNatural := s.descendedIso_pullback t (Iso.refl D) f
  simp only [CategoryTheory.Functor.mapIso_refl] at hNatural
  calc
    _ = (Scheme.Modules.pullback f).mapIso
        ((ObjectProperty.ι _).mapIso (s.descendedIso t (Iso.refl D))) ≪≫
          (ObjectProperty.ι _).mapIso (t.descendedPullbackIso f) ≪≫
            (ObjectProperty.ι _).mapIso ((t.pullback f).descendedIso v (Iso.refl _)) := by
      rw [CategoryTheory.Functor.mapIso_trans]
    _ = ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso f) ≪≫
          (ObjectProperty.ι _).mapIso
            ((s.pullback f).descendedIso (t.pullback f) (Iso.refl _))) ≪≫
          (ObjectProperty.ι _).mapIso ((t.pullback f).descendedIso v (Iso.refl _)) := by
      simpa only [Iso.trans_assoc] using congrArg
        (fun e => e ≪≫ (ObjectProperty.ι _).mapIso
          ((t.pullback f).descendedIso v (Iso.refl _))) hNatural
    _ = _ := by
      rw [← CategoryTheory.Functor.mapIso_trans, ← CategoryTheory.Functor.mapIso_trans,
        Iso.trans_assoc, FppfSetSplitting.descendedIso_comp, Iso.refl_trans]

/-- The actual free module preserves the inverse slice-site composition
constraint, with no flatness assumption on either morphism. -/
theorem freeFppfSetModulePullbackIso_comp_inv {T U V : Scheme.{u}}
    (D : FppfSetCarrier T) (hD : D.IsLocallySplit) (f : V ⟶ U) (g : U ⟶ T) :
    freeFppfSetModulePullbackIso D hD (f ≫ g) ≪≫
      freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) (f ≫ g)).obj D)
        ((fppfTopology.overMapPullback (Type u) f).obj
          ((fppfTopology.overMapPullback (Type u) g).obj D))
        (hD.pullback (f ≫ g)) ((hD.pullback g).pullback f)
        ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm =
      ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (freeFppfSetModulePullbackIso D hD g) ≪≫
          freeFppfSetModulePullbackIso ((fppfTopology.overMapPullback (Type u) g).obj D)
            (hD.pullback g) f := by
  let Dg : FppfSetCarrier U := (fppfTopology.overMapPullback (Type u) g).obj D
  let Dfg : FppfSetCarrier V := (fppfTopology.overMapPullback (Type u) (f ≫ g)).obj D
  let Dgf : FppfSetCarrier V := (fppfTopology.overMapPullback (Type u) f).obj Dg
  let s := D.splitting hD
  let t := FppfSetCarrier.splitting Dg (hD.pullback g)
  let v := FppfSetCarrier.splitting Dfg (hD.pullback (f ≫ g))
  let w := FppfSetCarrier.splitting Dgf ((hD.pullback g).pullback f)
  let e := ((fppfTopology.overMapPullbackComp (Type u) f g).app D).symm
  have hLeft := congrArg (fun a => a ≪≫
    freeFppfSetModuleIso Dfg Dgf (hD.pullback (f ≫ g)) ((hD.pullback g).pullback f) e)
      (freeFppfSetModulePullbackIso_eq_descendedIso D hD (f ≫ g))
  have hLeft' := hLeft.trans (s.mapped_pullback_descendedIso (f ≫ g) v w e)
  have hPost := mapped_descendedIso_postcomposition (s.pullback (f ≫ g))
    ((s.pullback g).pullback f) w e (s.descendedPullbackIso (f ≫ g))
  have hLeftNF : freeFppfSetModulePullbackIso D hD (f ≫ g) ≪≫
        freeFppfSetModuleIso Dfg Dgf (hD.pullback (f ≫ g)) ((hD.pullback g).pullback f) e =
      ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫
          (ObjectProperty.ι _).mapIso ((s.pullback g).descendedPullbackIso f ≪≫
            ((s.pullback g).pullback f).descendedIso w (Iso.refl _)) := by
    calc
      _ = _ := hLeft'
      _ = _ := hPost
      _ = (((Scheme.Modules.pullbackComp f g).app s.descendedModule.obj).symm ≪≫
            (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫
              (ObjectProperty.ι _).mapIso ((s.pullback g).descendedPullbackIso f)) ≪≫
                (ObjectProperty.ι _).mapIso
                  (((s.pullback g).pullback f).descendedIso w (Iso.refl _)) :=
        congrArg (fun a => a ≪≫ (ObjectProperty.ι _).mapIso
          (((s.pullback g).pullback f).descendedIso w (Iso.refl _)))
          (s.descendedPullbackIso_comp_inv f g)
      _ = _ := by
        rw [CategoryTheory.Functor.mapIso_trans]
        simp only [Iso.trans_assoc]
        rfl
  have hRightNF : ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (freeFppfSetModulePullbackIso D hD g) ≪≫
          freeFppfSetModulePullbackIso Dg (hD.pullback g) f =
      ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫
          (ObjectProperty.ι _).mapIso ((s.pullback g).descendedPullbackIso f ≪≫
            ((s.pullback g).pullback f).descendedIso w (Iso.refl _)) := by
    calc
      _ = ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
          (Scheme.Modules.pullback f).mapIso
            ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g ≪≫
              (s.pullback g).descendedIso t (Iso.refl _))) ≪≫
            (ObjectProperty.ι _).mapIso (t.descendedPullbackIso f ≪≫
              (t.pullback f).descendedIso w (Iso.refl _)) := by
        rw [freeFppfSetModulePullbackIso_eq_descendedIso D hD g,
          freeFppfSetModulePullbackIso_eq_descendedIso Dg (hD.pullback g) f]
      _ = ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
          (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫
            ((Scheme.Modules.pullback f).mapIso
              ((ObjectProperty.ι _).mapIso ((s.pullback g).descendedIso t (Iso.refl _))) ≪≫
                (ObjectProperty.ι _).mapIso (t.descendedPullbackIso f ≪≫
                  (t.pullback f).descendedIso w (Iso.refl _))) := by
        simp only [CategoryTheory.Functor.mapIso_trans, Iso.trans_assoc]
      _ = _ := congrArg
        (fun a => ((Scheme.Modules.pullbackComp f g).app (freeFppfSetModule D hD)).symm ≪≫
          (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedPullbackIso g)) ≪≫ a)
        ((s.pullback g).mapped_pullback_changeSplitting t f w)
  exact hLeftNF.trans hRightNF.symm

end SHIGURE.StackQuantities
