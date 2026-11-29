import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartMapLocalInclusion
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartLiftComparisons

/-! # Chart-image epimorphisms of actual atlas-generated residual families -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
/-- The actual quasi-coherent module pseudofunctor. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The faithful forget functor reflects monicity of an actual QC map. -/
private theorem qc_mono_of_native {X : Scheme.{u}} {M N : Q.obj (.mk (op X))}
    (f : M ⟶ N) (hf : Mono f.hom) : Mono f := by
  letI := hf
  constructor
  intro Z a b h
  apply ObjectProperty.hom_ext
  apply (cancel_mono f.hom).1
  exact congrArg (fun m => m.hom) h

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

/-- The original target chart source is retained as its actual QC module. -/
private def generatedChartSourceQC (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    Q.obj (.mk (op T.base)) :=
  ⟨chartSource P valid atlas hA T c d,chartSource_quasiCoherent P valid atlas hA T c d⟩

/-- The original target chart inclusion is an actual QC morphism. -/
private def generatedChartInclusionQC (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    generatedChartSourceQC P valid atlas hA T c d ⟶
      ⟨(residualAmbientFamily P valid atlas hA).module T,
        (residualAmbientFamily_properties P valid atlas hA).1 T⟩ :=
  ObjectProperty.homMk (chartInclusionToAmbient P valid atlas hA T c d)

/-- The original local image map is a morphism of actual pulled-back QC modules. -/
private def generatedChartLocalQC {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (z : s.cover.I₀) (i : atlas.cover.I₀) (h : s.cover.X z ⟶ atlas.cover.X i)
    (fac : h ≫ atlas.cover.f i = s.leg z) :
    (Q.map (s.cover.f z).op.toLoc).toFunctor.obj (s.descendedModule A) ⟶
      (Q.map (s.cover.f z).op.toLoc).toFunctor.obj (generatedChartSourceQC P valid atlas hA T c d) :=
  ObjectProperty.homMk (generatedSourceChartLocalMap P valid atlas hA A eA s c d hc hd z i h fac)

/-- The actual chart inclusion stays monic on the flat composite of two
cover projections, by its original coefficient-source comparison. -/
private theorem generatedChartPairMono {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) (i j : s.cover.I₀) :
    Mono ((Q.map (pullback.snd (s.cover.f i) (s.cover.f j) ≫ s.cover.f j).op.toLoc).toFunctor.map
      (generatedChartInclusionQC P valid atlas hA T c d)) := by
  let q := pullback.snd (s.cover.f i) (s.cover.f j) ≫ s.cover.f j
  haveI : Flat (s.cover.f i) := (s.cover.map_prop i).1
  haveI : Flat (s.cover.f j) := (s.cover.map_prop j).1
  haveI : Flat q := by dsimp only [q]; infer_instance
  haveI := chartInclusion_pullback_mono P valid atlas hA
    (CoGrothendieck.cartesianLift T.fiber q) c d
  apply qc_mono_of_native
  change Mono ((Scheme.Modules.pullback q).map
    (chartInclusion P valid atlas hA T c d ≫ (residualAmbientIso P valid atlas hA T).inv))
  rw [Functor.map_comp]
  infer_instance

/-- Full faithfulness of fppf descent glues the genuine local image maps.
Their overlap equations follow from the original ambient square and monicity. -/
def generatedSourceChartMapOnLiftsQC {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (index : s.cover.I₀ → atlas.cover.I₀)
    (leg : ∀ z, s.cover.X z ⟶ atlas.cover.X (index z))
    (fac : ∀ z, leg z ≫ atlas.cover.f (index z) = s.leg z)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    s.descendedModule A ⟶ generatedChartSourceQC P valid atlas hA T c d :=
  fppfLocalModuleMap s.cover (s.descendedModule A) (generatedChartSourceQC P valid atlas hA T c d)
    ⟨(residualAmbientFamily P valid atlas hA).module T,
      (residualAmbientFamily_properties P valid atlas hA).1 T⟩
    (s.ambientQCMap (residualAmbientFamily P valid atlas hA)
      (residualAmbientFamily_properties P valid atlas hA).1
      (residualAmbientFamily_properties P valid atlas hA).2.1
      (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 m)
    (generatedChartInclusionQC P valid atlas hA T c d)
    (fun z => generatedChartLocalQC P valid atlas hA A eA s c d hc hd z (index z) (leg z) (fac z))
    (fun z => by
      apply ObjectProperty.hom_ext
      exact generatedSourceChartLocalMap_inclusion P valid atlas hA A eA m hm s c d hc hd
        z (index z) (leg z) (fac z))
    (generatedChartPairMono P valid atlas hA s c d)

/-- The glued actual map preserves the original source inclusion. -/
theorem generatedSourceChartMapOnLiftsQC_inclusion {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (index : s.cover.I₀ → atlas.cover.I₀)
    (leg : ∀ z, s.cover.X z ⟶ atlas.cover.X (index z))
    (fac : ∀ z, leg z ≫ atlas.cover.f (index z) = s.leg z)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    generatedSourceChartMapOnLiftsQC P valid atlas hA A eA m hm s index leg fac c d hc hd ≫
      generatedChartInclusionQC P valid atlas hA T c d =
    s.ambientQCMap (residualAmbientFamily P valid atlas hA)
      (residualAmbientFamily_properties P valid atlas hA).1
      (residualAmbientFamily_properties P valid atlas hA).2.1
      (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 m := by
  unfold generatedSourceChartMapOnLiftsQC
  exact fppfLocalModuleMap_inclusion _ _ _ _ _ _ _ _ _

/-- Native epimorphicity descends from the actual local image maps. -/
theorem generatedSourceChartMapOnLiftsQC_epi {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (index : s.cover.I₀ → atlas.cover.I₀)
    (leg : ∀ z, s.cover.X z ⟶ atlas.cover.X (index z))
    (fac : ∀ z, leg z ≫ atlas.cover.f (index z) = s.leg z)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    Epi (generatedSourceChartMapOnLiftsQC P valid atlas hA A eA m hm s index leg fac c d hc hd).hom := by
  unfold generatedSourceChartMapOnLiftsQC
  apply fppfLocalModuleMap_epi
  intro z
  exact generatedSourceChartLocalMap_epi P valid atlas hA A eA s c d hc hd z (index z) (leg z) (fac z)

/-- The actual source family generated from the original atlas action
maps onto every original common-chart coefficient image. -/
def generatedSourceChartMap (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    (A.moduleOnStackData hA.2.2.1 hA.2.1).module T ⟶ chartSource P valid atlas hA T c d := by
  let s : StackAtlasLocalLifts F atlas.point T := StackAtlasModuleAction.testLifts hA.2.2.1 T
  let t : StackAtlasLocalLifts F atlas.point T := generatedChartLocalLifts P atlas s
  exact (generatedChartLiftComparisonIso hA.2.1 A s t).hom ≫
    (generatedSourceChartMapOnLiftsQC P valid atlas hA A eA m hm t
      (fun z => z.2) (fun z => generatedChartRefinementLeg P atlas s z)
      (fun _ => rfl) c d hc hd).hom

/-- The constructed chart image map is a native epimorphism on every
test, without flatness of the test or replacement of its original source. -/
theorem generatedSourceChartMap_epi (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    Epi (generatedSourceChartMap P valid atlas hA A eA m hm T c d hc hd) := by
  let s : StackAtlasLocalLifts F atlas.point T := StackAtlasModuleAction.testLifts hA.2.2.1 T
  let t : StackAtlasLocalLifts F atlas.point T := generatedChartLocalLifts P atlas s
  haveI := generatedSourceChartMapOnLiftsQC_epi P valid atlas hA A eA m hm t
    (fun z => z.2) (fun z => generatedChartRefinementLeg P atlas s z) (fun _ => rfl) c d hc hd
  change Epi ((generatedChartLiftComparisonIso hA.2.1 A s t).hom ≫
    (generatedSourceChartMapOnLiftsQC P valid atlas hA A eA m hm t
      (fun z => z.2) (fun z => generatedChartRefinementLeg P atlas s z)
      (fun _ => rfl) c d hc hd).hom)
  infer_instance

/-- The epimorphism retains the original generated source-to-ambient
morphism on every test and every actual common splitting. -/
theorem generatedSourceChartMap_inclusion (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    generatedSourceChartMap P valid atlas hA A eA m hm T c d hc hd ≫
      chartInclusionToAmbient P valid atlas hA T c d =
    A.ambientTestMap hA.2.2.1 (residualAmbientFamily P valid atlas hA)
      (residualAmbientFamily_properties P valid atlas hA).1
      (residualAmbientFamily_properties P valid atlas hA).2.1
      (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 m T := by
  let E : ModuleOnStackData F := residualAmbientFamily P valid atlas hA
  let hQC : E.IsQuasiCoherent := (residualAmbientFamily_properties P valid atlas hA).1
  let hCart : E.IsCartesian := (residualAmbientFamily_properties P valid atlas hA).2.1
  let hCoh : E.IsCoherent := (residualAmbientFamily_properties P valid atlas hA).2.2
  let s : StackAtlasLocalLifts F atlas.point T := StackAtlasModuleAction.testLifts hA.2.2.1 T
  let t : StackAtlasLocalLifts F atlas.point T := generatedChartLocalLifts P atlas s
  let g := generatedSourceChartMapOnLiftsQC P valid atlas hA A eA m hm t
    (fun z => z.2) (fun z => generatedChartRefinementLeg P atlas s z) (fun _ => rfl) c d hc hd
  have hg := congrArg (fun f => f.hom)
    (generatedSourceChartMapOnLiftsQC_inclusion P valid atlas hA A eA m hm t
      (fun z => z.2) (fun z => generatedChartRefinementLeg P atlas s z) (fun _ => rfl) c d hc hd)
  have hg' : g.hom ≫ chartInclusionToAmbient P valid atlas hA T c d =
      t.ambientMap E hQC hCart hCoh hA.2.1 m := hg
  change ((generatedChartLiftComparisonIso hA.2.1 A s t).hom ≫ g.hom) ≫
    chartInclusionToAmbient P valid atlas hA T c d = s.ambientMap E hQC hCart hCoh hA.2.1 m
  rw [Category.assoc, hg']
  exact generatedChartLiftComparisonIso_ambient E hQC hCart hCoh hA.2.1 s t m

end SHIGURE.StackQuantities.ResidualPieceSources
