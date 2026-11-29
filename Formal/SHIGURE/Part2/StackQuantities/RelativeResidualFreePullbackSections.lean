import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGenericGlobalPullback
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackSections

/-! # Actual affine pullback of original named free sections

Global section pullback is evaluated through the native adjunction unit and
restriction. The original globally split set carrier is transported without
changing its named labels or choosing module bases.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualFreePullbackSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- The actual pullback of a global section is its adjunction unit on
any source open, followed by the actual target restriction. -/
theorem modulePullbackSection_on {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (s : M.sections) (U : X.Opens) (V : Y.Opens)
    (inside : V ≤ f ⁻¹ᵁ U) :
    (modulePullbackSection f M s).val (op V) =
      ((Scheme.Modules.pullback f).obj M).val.map (homOfLE inside).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U))
          (s.val (op U))) := by
  let t := modulePullbackSection f M s
  have h := (modulePushforwardSectionsEquiv f ((Scheme.Modules.pullback f).obj M)).apply_symm_apply
    (SheafOfModules.sectionsMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) s)
  have hU := congrArg (fun q => q.val (op U)) h
  change t.val (op (f ⁻¹ᵁ U)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)) (s.val (op U)) at hU
  exact (PresheafOfModules.sections_property t (homOfLE inside).op).symm.trans
    (congrArg (((Scheme.Modules.pullback f).obj M).val.map (homOfLE inside).op) hU)

/-- A composite of module-sheaf morphisms evaluates on an open by applying
the first component map and then the second. -/
private theorem moduleComp_apply {Y : Scheme.{u}} {M N K : Y.Modules}
    (a : M ⟶ N) (b : N ⟶ K) (W : Y.Opens) (x : M.val.obj (op W)) :
    (a ≫ b).val.app (op W) x = b.val.app (op W) (a.val.app (op W) x) := rfl

/-- The forward component of a module-sheaf isomorphism cancels its inverse
on every section over an open. -/
private theorem iso_hom_inv_app {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (W : Y.Opens) (x : N.val.obj (op W)) :
    e.hom.val.app (op W) (e.inv.val.app (op W) x) = x :=
  congrArg (fun a : N ⟶ N => a.val.app (op W) x) e.inv_hom_id

/-- Affine pullback followed by the split free-module comparison sends the
free section with label `x` to the free section with the same label. -/
theorem splitFreeModulePullback_affine_freeSection {T T' : Scheme.{u}} (f : T' ⟶ T)
    {X : Type u} (x : X) (U : T.affineOpens) (V : T'.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    (splitFreeModulePullbackIso f X).hom.val.app (op V.1)
      (affinePullbackSectionsMap f (splitFreeModule T X) U V inside
        ((SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U.1))) =
      (SheafOfModules.freeSection (R := T'.ringCatSheaf) x).val (op V.1) := by
  let s := SheafOfModules.freeSection (R := T.ringCatSheaf) x
  have hs := modulePullbackSection_on f (splitFreeModule T X) s U.1 V.1 inside
  have h := congrArg (fun q => q.val (op V.1)) (splitFreeModulePullbackIso_section f x)
  change (splitFreeModulePullbackIso f X).hom.val.app (op V.1)
    ((modulePullbackSection f (splitFreeModule T X) s).val (op V.1)) = _ at h
  exact (congrArg ((splitFreeModulePullbackIso f X).hom.val.app (op V.1)) hs.symm).trans h

/-- Under the given splitting and set-carrier pullback isomorphism, the
transported free-module section retains its named label in the pulled splitting. -/
theorem originalFreePullback_affine_namedSection {T T' : Scheme.{u}} (f : T' ⟶ T)
    (D : FppfSetCarrier T) (D' : FppfSetCarrier T')
    (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit)
    {X : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (α : (fppfTopology.overMapPullback (Type u) f).obj D ≅ D')
    (U : T.affineOpens) (V : T'.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (x : X) :
    let H := fppfTopology.overMapPullback (Type u) f
    let eSheaf : D ≅ splitFppfSet T X := (fullyFaithfulSheafToPresheaf _ _).preimageIso e
    let ePull : D'.val ≅ splitSetPresheaf T' X :=
      (sheafToPresheaf _ _).mapIso (α.symm ≪≫ H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X)
    let τ := (freeFppfSetModulePullbackIso D hD f).hom ≫
      (freeFppfSetModuleIso (H.obj D) D' (hD.pullback f) hD' α).hom
    (freeFppfSetModuleSplitIso D' hD' ePull).hom.val.app (op V.1)
      (τ.val.app (op V.1) (affinePullbackSectionsMap f (freeFppfSetModule D hD) U V inside
        ((freeFppfSetModuleSplitIso D hD e).inv.val.app (op U.1)
          ((SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U.1))))) =
      (SheafOfModules.freeSection (R := T'.ringCatSheaf) x).val (op V.1) := by
  let H := fppfTopology.overMapPullback (Type u) f
  let eSheaf : D ≅ splitFppfSet T X := (fullyFaithfulSheafToPresheaf _ _).preimageIso e
  let ePull : D'.val ≅ splitSetPresheaf T' X :=
    (sheafToPresheaf _ _).mapIso (α.symm ≪≫ H.mapIso eSheaf ≪≫ splitFppfSetPullbackIso f X)
  let src := freeFppfSetModuleSplitIso D hD e
  let dst := freeFppfSetModuleSplitIso D' hD' ePull
  let τ := (freeFppfSetModulePullbackIso D hD f).hom ≫
    (freeFppfSetModuleIso (H.obj D) D' (hD.pullback f) hD' α).hom
  let v := (SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U.1)
  let w := affinePullbackSectionsMap f (freeFppfSetModule D hD) U V inside (src.inv.val.app (op U.1) v)
  have square : (Scheme.Modules.pullback f).map src.hom ≫ (splitFreeModulePullbackIso f X).hom =
      τ ≫ dst.hom := freeFppfSetModuleSplitIso_pullback_transport f D D' hD hD' e α
  have hs := congrArg (fun q : (Scheme.Modules.pullback f).obj (freeFppfSetModule D hD) ⟶
      splitFreeModule T' X => q.val.app (op V.1) w) square
  have hn := affinePullbackSectionsMap_naturality f src.hom U V inside (src.inv.val.app (op U.1) v)
  have hv := congrArg (affinePullbackSectionsMap f (splitFreeModule T X) U V inside)
    (iso_hom_inv_app src U.1 v)
  change dst.hom.val.app (op V.1) (τ.val.app (op V.1) w) = _
  calc
    _ = ((Scheme.Modules.pullback f).map src.hom ≫ (splitFreeModulePullbackIso f X).hom).val.app
        (op V.1) w := hs.symm
    _ = (splitFreeModulePullbackIso f X).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (splitFreeModule T X) U V inside v) :=
      (moduleComp_apply _ _ V.1 w).trans
        (congrArg ((splitFreeModulePullbackIso f X).hom.val.app (op V.1)) (hn.trans hv))
    _ = _ := splitFreeModulePullback_affine_freeSection f x U V inside

end SHIGURE.StackQuantities.ResidualFreePullbackSections
