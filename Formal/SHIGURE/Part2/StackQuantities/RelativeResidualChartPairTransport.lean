import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourcePullback
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAmbient

/-! # Original residual transport across two flat structural arrows

The two sources are pulled back as full modules, then compared by the actual
locally constant change of splitting on their common structural test.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualChartPairTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources ResidualTransport
universe u

/-- Conjugating a source isomorphism by its endpoint frames preserves the shared original
inclusion. -/
private theorem iso_middle_inclusion {K : Type*} [Category* K]
    {A B C D N : K} (a : A ≅ C) (b : B ≅ D) (e : C ≅ D)
    (i : C ⟶ N) (j : D ⟶ N) (he : e.hom ≫ j = i) :
    (a ≪≫ e ≪≫ b.symm).hom ≫ (b.hom ≫ j) = a.hom ≫ i := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rewrite [he]
  rfl

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Pull the original chart inclusion into the symmetric-algebra ambient on the common
structural test. -/
private def leftInclusion {Ti Ty : CoGrothendieck F} (gi : Ty ⟶ Ti)
    (ci : CommonSplittingChart B Ti) (di : CommonLawSplittingChart P Ti ci) :=
  (Scheme.Modules.pullback gi.base).map (chartInclusion P valid atlas hA Ti ci di) ≫
    (chartAmbientPullbackIso P valid atlas hA gi).hom

variable {Ti Tj Ty : CoGrothendieck F} (gi : Ty ⟶ Ti) (gj : Ty ⟶ Tj)
    [Flat gi.base] [Flat gj.base]
    (ci : CommonSplittingChart B Ti) (cj : CommonSplittingChart B Tj)
    (di : CommonLawSplittingChart P Ti ci) (dj : CommonLawSplittingChart P Tj cj)
    (hci₀ : ci.PreservesOperations) (hcj₀ : cj.PreservesOperations)
    (hdi₀ : di.PreservesInputs) (hdj₀ : dj.PreservesInputs)

/-- Original chart sources over a common test are compared by flat source
pullback and actual locally constant splitting transport. -/
def chartPairSourceIso :
    (Scheme.Modules.pullback gi.base).obj (chartSource P valid atlas hA Ti ci di) ≅
      (Scheme.Modules.pullback gj.base).obj (chartSource P valid atlas hA Tj cj dj) := by
  let ci' := pullbackCommonChart valid.1 gi ci
  let cj' := pullbackCommonChart valid.1 gj cj
  let di' := pullbackCommonLawChart P valid.1 gi ci di
  let dj' := pullbackCommonLawChart P valid.1 gj cj dj
  have hci : ci'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gi ci hci₀
  have hcj : cj'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gj cj hcj₀
  have hdi : di'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gi ci di hdi₀
  have hdj : dj'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gj cj dj hdj₀
  let a := chartSourcePullbackIso P valid atlas hA gi ci di
  let b := chartSourcePullbackIso P valid atlas hA gj cj dj
  let e := chartSourceSplittingIso P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  change (Scheme.Modules.pullback gi.base).obj (chartSource P valid atlas hA Ti ci di) ≅
    (Scheme.Modules.pullback gj.base).obj (chartSource P valid atlas hA Tj cj dj)
  exact a ≪≫ e ≪≫ b.symm

/-- The full-source comparison preserves the original native symmetric-algebra inclusions. -/
theorem chartPairSourceIso_inclusion :
    (chartPairSourceIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀).hom ≫
        (Scheme.Modules.pullback gj.base).map (chartInclusion P valid atlas hA Tj cj dj) ≫
          (chartAmbientPullbackIso P valid atlas hA gj).hom =
      (Scheme.Modules.pullback gi.base).map (chartInclusion P valid atlas hA Ti ci di) ≫
        (chartAmbientPullbackIso P valid atlas hA gi).hom := by
  let ci' := pullbackCommonChart valid.1 gi ci
  let cj' := pullbackCommonChart valid.1 gj cj
  let di' := pullbackCommonLawChart P valid.1 gi ci di
  let dj' := pullbackCommonLawChart P valid.1 gj cj dj
  have hci : ci'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gi ci hci₀
  have hcj : cj'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gj cj hcj₀
  have hdi : di'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gi ci di hdi₀
  have hdj : dj'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gj cj dj hdj₀
  let a := chartSourcePullbackIso P valid atlas hA gi ci di
  let b := chartSourcePullbackIso P valid atlas hA gj cj dj
  let e := chartSourceSplittingIso P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  let ni := chartInclusion P valid atlas hA Ty ci' di'
  let nj := chartInclusion P valid atlas hA Ty cj' dj'
  have ha : a.hom ≫ ni = leftInclusion P valid atlas hA gi ci di :=
    chartSourcePullbackMap_inclusion P valid atlas hA gi ci di
  have hb : b.hom ≫ nj = leftInclusion P valid atlas hA gj cj dj :=
    chartSourcePullbackMap_inclusion P valid atlas hA gj cj dj
  have he : e.hom ≫ nj = ni :=
    chartSourceSplittingIso_inclusion P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  change (a ≪≫ e ≪≫ b.symm).hom ≫ leftInclusion P valid atlas hA gj cj dj =
    leftInclusion P valid atlas hA gi ci di
  exact (congrArg ((a ≪≫ e ≪≫ b.symm).hom ≫ ·) hb.symm).trans
    ((iso_middle_inclusion a b e ni nj he).trans ha)


/-- The constructed comparison is equivariant in the actual reconstructed
symmetric-algebra module through its original stack transitions. -/
theorem chartPairSourceIso_ambient :
    (chartPairSourceIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀).hom ≫
        (Scheme.Modules.pullback gj.base).map (chartInclusionToAmbient P valid atlas hA Tj cj dj) ≫
          (residualAmbientFamily P valid atlas hA).transition gj =
      (Scheme.Modules.pullback gi.base).map (chartInclusionToAmbient P valid atlas hA Ti ci di) ≫
        (residualAmbientFamily P valid atlas hA).transition gi := by
  have square := congrArg (fun z => z ≫ (residualAmbientIso P valid atlas hA Ty).inv)
    (chartPairSourceIso_inclusion P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀)
  change (chartPairSourceIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀).hom ≫
        (Scheme.Modules.pullback gj.base).map
          (chartInclusion P valid atlas hA Tj cj dj ≫ (residualAmbientIso P valid atlas hA Tj).inv) ≫
          (residualAmbientFamily P valid atlas hA).transition gj =
      (Scheme.Modules.pullback gi.base).map
          (chartInclusion P valid atlas hA Ti ci di ≫ (residualAmbientIso P valid atlas hA Ti).inv) ≫
        (residualAmbientFamily P valid atlas hA).transition gi
  simp only [Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, residualAmbientIso_transition_inv P valid atlas hA gi,
    residualAmbientIso_transition_inv P valid atlas hA gj] using square

/-- The actual full-source isomorphism lifts to the original QC objects. -/
def chartPairSourceQCIso :
    (quasiCoherentModulesPseudofunctor.map gi.base.op.toLoc).toFunctor.obj
        ⟨chartSource P valid atlas hA Ti ci di, chartSource_quasiCoherent P valid atlas hA Ti ci di⟩ ≅
      (quasiCoherentModulesPseudofunctor.map gj.base.op.toLoc).toFunctor.obj
        ⟨chartSource P valid atlas hA Tj cj dj, chartSource_quasiCoherent P valid atlas hA Tj cj dj⟩ :=
  ObjectProperty.isoMk _ (chartPairSourceIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀)

/-- Forgetting the QC comparison gives its original full-source map. -/
theorem chartPairSourceQCIso_hom :
    (chartPairSourceQCIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀).hom.hom =
      (chartPairSourceIso P valid atlas hA gi gj ci cj di dj hci₀ hcj₀ hdi₀ hdj₀).hom := rfl

end SHIGURE.StackQuantities.ResidualChartPairTransport
