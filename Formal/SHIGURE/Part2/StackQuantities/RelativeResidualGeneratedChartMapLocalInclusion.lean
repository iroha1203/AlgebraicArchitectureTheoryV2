import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartMapLocal
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartNativeFrames

/-! # Original ambient squares for generated local chart images -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open StackModuleAtlasActionConstruction AtlasAmbientRecovery
universe u
/-- The actual quasi-coherent module pseudofunctor. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Native projection preserves an actual QC pullback map. -/
private theorem qc_map_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : Q.obj (.mk (op X))} (m : M ⟶ N) :
    ((Q.map f.op.toLoc).toFunctor.map m).hom = (Scheme.Modules.pullback f).map m.hom := rfl

/-- Native projection preserves composition of actual QC morphisms. -/
private theorem qc_comp_hom {X : Scheme.{u}} {M N K : Q.obj (.mk (op X))}
    (f : M ⟶ N) (g : N ⟶ K) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The native map on an actual lifting component is its original atlas
map followed by the original ambient recovery component. -/
private theorem originalAmbientMap_native_local {F : StackGeometry.SchemePF.{u}}
    {X : Scheme.{u}} {x : F.obj (.mk (op X))} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {A : StackAtlasModuleAction F x} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T)
    (m : StackAtlasModuleAction.Hom A (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x))
    (i : s.cover.I₀) :
    (Scheme.Modules.pullback (s.cover.f i)).map (s.ambientMap E hQC hCart hCoh hF m) =
      (s.descendedLocalIso A i).hom.hom ≫
        (Scheme.Modules.pullback (s.leg i)).map m.hom.hom ≫
          ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i).hom := by
  have h := congrArg (fun m => m.hom) (s.ambientQCMap_local E hQC hCart hCoh hF m i)
  change ((Q.map (s.cover.f i).op.toLoc).toFunctor.map
      (s.ambientQCMap E hQC hCart hCoh hF m)).hom =
    ((s.descendedModuleComparison A).hom.hom i).hom ≫
      ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom).hom ≫
        ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i).hom at h
  rw [qc_map_hom, qc_map_hom] at h
  exact h

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)
    (A : StackAtlasModuleAction F atlas.point)
    (eA : A.module ≅ commonAtlasResidualModule P valid atlas hA)
    (m : StackAtlasModuleAction.Hom A (StackAtlasModuleAction.ofModuleOnStackData
      (residualAmbientFamily P valid atlas hA)
      (residualAmbientFamily_properties P valid atlas hA).1
      (residualAmbientFamily_properties P valid atlas hA).2.1
      (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 atlas.point))
    (hm : m.hom = eA.hom ≫ commonAtlasResidualMap P valid atlas hA)

include hm

/-- The actual local epimorphism preserves the original source map into
the actual reconstructed symmetric algebra, by original atlas normalization. -/
theorem generatedSourceChartLocalMap_inclusion {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (z : s.cover.I₀) (i : atlas.cover.I₀) (h : s.cover.X z ⟶ atlas.cover.X i)
    (fac : h ≫ atlas.cover.f i = s.leg z) :
    generatedSourceChartLocalMap P valid atlas hA A eA s c d hc hd z i h fac ≫
      (Scheme.Modules.pullback (s.cover.f z)).map (chartInclusionToAmbient P valid atlas hA T c d) =
    (Scheme.Modules.pullback (s.cover.f z)).map
      (s.ambientMap (residualAmbientFamily P valid atlas hA)
        (residualAmbientFamily_properties P valid atlas hA).1
        (residualAmbientFamily_properties P valid atlas hA).2.1
        (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 m) := by
  let E : ModuleOnStackData F := residualAmbientFamily P valid atlas hA
  let hQC : E.IsQuasiCoherent := (residualAmbientFamily_properties P valid atlas hA).1
  let hCart : E.IsCartesian := (residualAmbientFamily_properties P valid atlas hA).2.1
  let hCoh : E.IsCoherent := (residualAmbientFamily_properties P valid atlas hA).2.2
  let r := s.leg z
  let q := s.cover.f z
  let Ti := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let gi := originalChartPieceArrow atlas.point (atlas.cover.f i) h r fac
  let gj : CoGrothendieck.domainCartesianLift atlas.point r ⟶ T := ⟨q,(s.comparison z).hom⟩
  haveI : Flat gj.base := (s.cover.map_prop z).1
  let a := (s.descendedLocalIso A z).hom.hom
  let b := (Scheme.Modules.pullback r).map eA.hom.hom
  let c₀ := (originalAtlasChartTestIso P valid atlas hA r i h fac).hom.hom
  let p := chartImagePairMap P valid atlas hA gi gj (atlas.splitting i) c
    (atlas.lawSplitting i) d (hA.2.2.2.1 i) hc (hA.2.2.2.2 i) hd
  let j := (Scheme.Modules.pullback q).map (chartInclusionToAmbient P valid atlas hA T c d)
  let u := E.transition gj
  haveI : IsIso u := hCart gj
  let n := (Scheme.Modules.pullback h).map
    (chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i))
  let t := E.transition gi
  let v := (Scheme.Modules.pullback r).map (commonAtlasResidualMap P valid atlas hA).hom
  let w := E.transition (CoGrothendieck.cartesianLift atlas.point r)
  let original := (Scheme.Modules.pullback r).map m.hom.hom
  let recovery := ((E.atlasDescentIso hQC hCart hCoh hA.2.1 atlas.point s).hom.hom z).hom
  let ambient := (Scheme.Modules.pullback q).map (s.ambientMap E hQC hCart hCoh hA.2.1 m)
  have hp : p ≫ j ≫ u = n ≫ t :=
    chartImagePairMap_ambient P valid atlas hA gi gj (atlas.splitting i) c
      (atlas.lawSplitting i) d (hA.2.2.2.1 i) hc (hA.2.2.2.2 i) hd
  have hs : c₀ ≫ n ≫ t = v ≫ w :=
    originalAtlasChartTestIso_ambient P valid atlas hA r i h fac
  have hb : original = b ≫ v := by
    dsimp only [original,b,v]
    rw [hm, qc_comp_hom, CategoryTheory.Functor.map_comp]
  have hr : recovery ≫ u = w := by
    have hd₀ := originalAmbientDescentComponent_crossHom E hQC hCart hCoh hA.2.1 atlas.point s z
    have hr₀ := originalAmbientCrossHom_transition E hCart hCoh atlas.point T.fiber r q (s.comparison z)
    exact (congrArg (fun f => f ≫ u) hd₀).trans hr₀
  have ha : ambient = a ≫ original ≫ recovery :=
    originalAmbientMap_native_local E hQC hCart hCoh hA.2.1 s m z
  change (a ≫ b ≫ c₀ ≫ p) ≫ j = ambient
  exact generated_local_image_square a b c₀ p j u n t v w original recovery ambient hp hs hb hr ha

end SHIGURE.StackQuantities.ResidualPieceSources
