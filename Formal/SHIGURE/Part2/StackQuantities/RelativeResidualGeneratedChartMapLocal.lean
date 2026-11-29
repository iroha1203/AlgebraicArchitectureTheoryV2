import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartFrames
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartLocalMaps

/-! # Local epimorphic images of genuinely generated residual sources -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open StackModuleAtlasActionConstruction AtlasAmbientRecovery
universe u
/-- The actual quasi-coherent module pseudofunctor. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Forgetting a genuine QC isomorphism preserves its native invertibility. -/
private theorem qc_iso_hom_isIso {X : Scheme.{u}} {M N : Q.obj (.mk (op X))}
    (e : M ≅ N) : IsIso e.hom.hom := by
  change IsIso ((quasiCoherentModulesProperty.prop (.mk (op X))).ι.map e.hom)
  infer_instance

/-- A local image square follows from original source, recovery and
coefficient-image equations, using only the actual target transition's monicity. -/
theorem generated_local_image_square {C : Type*} [Category C]
    {S L M N K V U W H : C}
    (a : S ⟶ L) (b : L ⟶ M) (c : M ⟶ N) (p : N ⟶ K)
    (j : K ⟶ V) (u : V ⟶ W) [Mono u]
    (n : N ⟶ U) (t : U ⟶ W) (m : M ⟶ H) (r : H ⟶ W)
    (hm : L ⟶ H) (d : H ⟶ V) (ambient : S ⟶ V)
    (hp : p ≫ j ≫ u = n ≫ t)
    (hc : c ≫ n ≫ t = m ≫ r)
    (hb : hm = b ≫ m) (hd : d ≫ u = r)
    (ha : ambient = a ≫ hm ≫ d) :
    (a ≫ b ≫ c ≫ p) ≫ j = ambient := by
  apply (cancel_mono u).1
  simp only [Category.assoc]
  rw [hp, hc]
  rw [ha, hb]
  simp only [Category.assoc]
  rw [hd]

/-- Compatibility alias for `generated_local_image_square`; use the snake_case API. -/
@[deprecated generated_local_image_square (since := "2026-11-28")]
theorem generatedLocalImageSquare {C : Type*} [Category C]
    {S L M N K V U W H : C}
    (a : S ⟶ L) (b : L ⟶ M) (c : M ⟶ N) (p : N ⟶ K)
    (j : K ⟶ V) (u : V ⟶ W) [Mono u]
    (n : N ⟶ U) (t : U ⟶ W) (m : M ⟶ H) (r : H ⟶ W)
    (hm : L ⟶ H) (d : H ⟶ V) (ambient : S ⟶ V)
    (hp : p ≫ j ≫ u = n ≫ t)
    (hc : c ≫ n ≫ t = m ≫ r)
    (hb : hm = b ≫ m) (hd : d ≫ u = r)
    (ha : ambient = a ≫ hm ≫ d) :
    (a ≫ b ≫ c ≫ p) ≫ j = ambient := by
  exact generated_local_image_square a b c p j u n t m r hm d ambient hp hc hb hd ha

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

/-- A local structural comparison maps the original pulled-back atlas
module onto the full chart source pulled along the actual fppf test leg. -/
def generatedSourceChartLocalMap {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (z : s.cover.I₀) (i : atlas.cover.I₀) (h : s.cover.X z ⟶ atlas.cover.X i)
    (fac : h ≫ atlas.cover.f i = s.leg z) :
    (Scheme.Modules.pullback (s.cover.f z)).obj (s.descendedModule A).obj ⟶
      (Scheme.Modules.pullback (s.cover.f z)).obj (chartSource P valid atlas hA T c d) := by
  let gi := originalChartPieceArrow atlas.point (atlas.cover.f i) h (s.leg z) fac
  let gj : CoGrothendieck.domainCartesianLift atlas.point (s.leg z) ⟶ T :=
    ⟨s.cover.f z,(s.comparison z).hom⟩
  haveI : Flat gj.base := (s.cover.map_prop z).1
  exact (s.descendedLocalIso A z).hom.hom ≫
    (Scheme.Modules.pullback (s.leg z)).map eA.hom.hom ≫
    (originalAtlasChartTestIso P valid atlas hA (s.leg z) i h fac).hom.hom ≫
    chartImagePairMap P valid atlas hA gi gj (atlas.splitting i) c
      (atlas.lawSplitting i) d (hA.2.2.2.1 i) hc (hA.2.2.2.2 i) hd

/-- Each local comparison is a native epimorphism, retaining the entire
original generated source on its nonflat atlas leg. -/
theorem generatedSourceChartLocalMap_epi {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (z : s.cover.I₀) (i : atlas.cover.I₀) (h : s.cover.X z ⟶ atlas.cover.X i)
    (fac : h ≫ atlas.cover.f i = s.leg z) :
    Epi (generatedSourceChartLocalMap P valid atlas hA A eA s c d hc hd z i h fac) := by
  let gi := originalChartPieceArrow atlas.point (atlas.cover.f i) h (s.leg z) fac
  let gj : CoGrothendieck.domainCartesianLift atlas.point (s.leg z) ⟶ T :=
    ⟨s.cover.f z,(s.comparison z).hom⟩
  haveI : Flat gj.base := (s.cover.map_prop z).1
  haveI := chartImagePairMap_epi P valid atlas hA gi gj (atlas.splitting i) c
    (atlas.lawSplitting i) d (hA.2.2.2.1 i) hc (hA.2.2.2.2 i) hd
  haveI := qc_iso_hom_isIso (s.descendedLocalIso A z)
  haveI := qc_iso_hom_isIso eA
  haveI := qc_iso_hom_isIso (originalAtlasChartTestIso P valid atlas hA (s.leg z) i h fac)
  change Epi ((s.descendedLocalIso A z).hom.hom ≫
    (Scheme.Modules.pullback (s.leg z)).map eA.hom.hom ≫
    (originalAtlasChartTestIso P valid atlas hA (s.leg z) i h fac).hom.hom ≫
    chartImagePairMap P valid atlas hA gi gj (atlas.splitting i) c
      (atlas.lawSplitting i) d (hA.2.2.2.1 i) hc (hA.2.2.2.2 i) hd)
  infer_instance

end SHIGURE.StackQuantities.ResidualPieceSources
