import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualChartPairTransport
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdealPullbackEpi

/-! # Epimorphic chart images of full original residual sources

A source pulled back along an arbitrary structural arrow maps onto the
native coefficient ideal. A flat comparison on the target retains its
full source. The construction uses the actual locally constant splitting
comparison and preserves the original ambient inclusions.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualTransport ResidualNativeIdeals ResidualCharts ResidualAffineIdeals
universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Arbitrary structural pullback of the full original chart source maps
onto its native coefficient image, including for nonflat arrows. -/
theorem chartSourcePullbackMap_epi {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    Epi (chartSourcePullbackMap P valid atlas hA f c d) := by
  unfold chartSourcePullbackMap
  exact nativeIdealPullbackMap_epi _ _ _ _ _ _ _ _ _ _ _

/-- Inclusion API for `chartImagePairMap_inclusion`: cancel the target
comparison and use the supplied inclusion square for the middle isomorphism. -/
private theorem map_middle_inclusion {K : Type*} [Category* K]
    {A B C D N : K} (a : A ⟶ C) (b : B ≅ D) (e : C ≅ D)
    (i : C ⟶ N) (j : D ⟶ N) (he : e.hom ≫ j = i) :
    (a ≫ e.hom ≫ b.inv) ≫ (b.hom ≫ j) = a ≫ i := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [he]

variable {Ti Tj Ty : CoGrothendieck F} (gi : Ty ⟶ Ti) (gj : Ty ⟶ Tj)
    [Flat gj.base]
    (ci : CommonSplittingChart B Ti) (cj : CommonSplittingChart B Tj)
    (di : CommonLawSplittingChart P Ti ci) (dj : CommonLawSplittingChart P Tj cj)
    (hci : ci.PreservesOperations) (hcj : cj.PreservesOperations)
    (hdi : di.PreservesInputs) (hdj : dj.PreservesInputs)

/-- The full source on an arbitrary leg maps to the full source on a flat
leg through the actual coefficient image and locally constant splitting. -/
def chartImagePairMap :
    (Scheme.Modules.pullback gi.base).obj (chartSource P valid atlas hA Ti ci di) ⟶
      (Scheme.Modules.pullback gj.base).obj (chartSource P valid atlas hA Tj cj dj) :=
  chartSourcePullbackMap P valid atlas hA gi ci di ≫
    (chartSourceSplittingIso P valid atlas hA Ty
      (pullbackCommonChart valid.1 gi ci) (pullbackCommonChart valid.1 gj cj)
      (pullbackCommonLawChart P valid.1 gi ci di) (pullbackCommonLawChart P valid.1 gj cj dj)
      (pullbackCommonChart_preservesOperations valid.1 valid.2.2.1 gi ci hci)
      (pullbackCommonChart_preservesOperations valid.1 valid.2.2.1 gj cj hcj)
      (pullbackCommonLawChart_preservesInputs P valid.1 valid.2.2.2.2.2 gi ci di hdi)
      (pullbackCommonLawChart_preservesInputs P valid.1 valid.2.2.2.2.2 gj cj dj hdj)).hom ≫
    (chartSourcePullbackIso P valid atlas hA gj cj dj).inv

/-- The arbitrary-leg comparison is a native epimorphism, without assuming
flatness or injectivity of the original source on that leg. -/
theorem chartImagePairMap_epi :
    Epi (chartImagePairMap P valid atlas hA gi gj ci cj di dj hci hcj hdi hdj) := by
  haveI := chartSourcePullbackMap_epi P valid atlas hA gi ci di
  unfold chartImagePairMap
  infer_instance

/-- The epimorphic image comparison preserves the actual native symmetric
algebra inclusion and the two original structural transitions. -/
theorem chartImagePairMap_inclusion :
    chartImagePairMap P valid atlas hA gi gj ci cj di dj hci hcj hdi hdj ≫
      (Scheme.Modules.pullback gj.base).map (chartInclusion P valid atlas hA Tj cj dj) ≫
        (chartAmbientPullbackIso P valid atlas hA gj).hom =
    (Scheme.Modules.pullback gi.base).map (chartInclusion P valid atlas hA Ti ci di) ≫
      (chartAmbientPullbackIso P valid atlas hA gi).hom := by
  let ci' := pullbackCommonChart valid.1 gi ci
  let cj' := pullbackCommonChart valid.1 gj cj
  let di' := pullbackCommonLawChart P valid.1 gi ci di
  let dj' := pullbackCommonLawChart P valid.1 gj cj dj
  have hci' : ci'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gi ci hci
  have hcj' : cj'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gj cj hcj
  have hdi' : di'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gi ci di hdi
  have hdj' : dj'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gj cj dj hdj
  let a := chartSourcePullbackMap P valid atlas hA gi ci di
  let b := chartSourcePullbackIso P valid atlas hA gj cj dj
  let e := chartSourceSplittingIso P valid atlas hA Ty ci' cj' di' dj' hci' hcj' hdi' hdj'
  let ni := chartInclusion P valid atlas hA Ty ci' di'
  let nj := chartInclusion P valid atlas hA Ty cj' dj'
  have ha : a ≫ ni = (Scheme.Modules.pullback gi.base).map
      (chartInclusion P valid atlas hA Ti ci di) ≫ (chartAmbientPullbackIso P valid atlas hA gi).hom :=
    chartSourcePullbackMap_inclusion P valid atlas hA gi ci di
  have hb : b.hom ≫ nj = (Scheme.Modules.pullback gj.base).map
      (chartInclusion P valid atlas hA Tj cj dj) ≫ (chartAmbientPullbackIso P valid atlas hA gj).hom :=
    chartSourcePullbackMap_inclusion P valid atlas hA gj cj dj
  have he : e.hom ≫ nj = ni :=
    chartSourceSplittingIso_inclusion P valid atlas hA Ty ci' cj' di' dj' hci' hcj' hdi' hdj'
  change (a ≫ e.hom ≫ b.inv) ≫ _ = _
  exact (congrArg ((a ≫ e.hom ≫ b.inv) ≫ ·) hb.symm).trans
    ((map_middle_inclusion a b e ni nj he).trans ha)

/-- The same constructed epimorphism preserves the original reconstructed
ambient family, with its actual arbitrary structural transition maps. -/
theorem chartImagePairMap_ambient :
    chartImagePairMap P valid atlas hA gi gj ci cj di dj hci hcj hdi hdj ≫
      (Scheme.Modules.pullback gj.base).map (chartInclusionToAmbient P valid atlas hA Tj cj dj) ≫
        (residualAmbientFamily P valid atlas hA).transition gj =
    (Scheme.Modules.pullback gi.base).map (chartInclusionToAmbient P valid atlas hA Ti ci di) ≫
      (residualAmbientFamily P valid atlas hA).transition gi := by
  have square := congrArg (fun z => z ≫ (residualAmbientIso P valid atlas hA Ty).inv)
    (chartImagePairMap_inclusion P valid atlas hA gi gj ci cj di dj hci hcj hdi hdj)
  change chartImagePairMap P valid atlas hA gi gj ci cj di dj hci hcj hdi hdj ≫
      (Scheme.Modules.pullback gj.base).map
        (chartInclusion P valid atlas hA Tj cj dj ≫ (residualAmbientIso P valid atlas hA Tj).inv) ≫
        (residualAmbientFamily P valid atlas hA).transition gj =
    (Scheme.Modules.pullback gi.base).map
      (chartInclusion P valid atlas hA Ti ci di ≫ (residualAmbientIso P valid atlas hA Ti).inv) ≫
      (residualAmbientFamily P valid atlas hA).transition gi
  simp only [Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, residualAmbientIso_transition_inv P valid atlas hA gi,
    residualAmbientIso_transition_inv P valid atlas hA gj] using square

end SHIGURE.StackQuantities.ResidualPieceSources
