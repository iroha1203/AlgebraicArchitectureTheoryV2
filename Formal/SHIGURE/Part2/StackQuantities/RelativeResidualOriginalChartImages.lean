import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartMaps
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOnStack
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAmbientSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualChartSemantics

/-! # The original generated source and its chart images

The action, atlas comparison and equivariant map are all generated from
the original primitive and Law data. Their actual source maps onto each
valid common-chart image on arbitrary tests, including nonflat tests.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources ResidualGroupoidSources ResidualScalarEvaluation ResidualChartSemantics
universe u

/-- Cancellation through an actual epimorphism detects zero composites. -/
private theorem epi_composite_eq_zero_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {M N V : C} (e : M ⟶ N) [Epi e] (m : N ⟶ V) : e ≫ m = 0 ↔ m = 0 := by
  constructor
  · intro h
    apply (cancel_epi e).1
    simpa only [comp_zero] using h
  · rintro rfl
    exact comp_zero

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual original full source maps to the actual chart image. -/
def originalResidualChartMap (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    (originalResidualModule P valid atlas hA).module T ⟶ chartSource P valid atlas hA T c d :=
  generatedSourceChartMap P valid atlas hA (residualAtlasAction P valid atlas hA)
    (residualAtlasSourceIso P valid atlas hA) (residualAtlasMap P valid atlas hA)
    (residualAtlasMap_hom P valid atlas hA) T c d hc hd

/-- The image map is an epimorphism on every original test, without requiring flatness. -/
theorem originalResidualChartMap_epi (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    Epi (originalResidualChartMap P valid atlas hA T c d hc hd) :=
  generatedSourceChartMap_epi P valid atlas hA (residualAtlasAction P valid atlas hA)
    (residualAtlasSourceIso P valid atlas hA) (residualAtlasMap P valid atlas hA)
    (residualAtlasMap_hom P valid atlas hA) T c d hc hd

/-- The actual original chart image map retains the original generated inclusion. -/
theorem originalResidualChartMap_inclusion (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    originalResidualChartMap P valid atlas hA T c d hc hd ≫
        chartInclusionToAmbient P valid atlas hA T c d =
      originalResidualInclusion P valid atlas hA T :=
  generatedSourceChartMap_inclusion P valid atlas hA (residualAtlasAction P valid atlas hA)
    (residualAtlasSourceIso P valid atlas hA) (residualAtlasMap P valid atlas hA)
    (residualAtlasMap_hom P valid atlas hA) T c d hc hd

/-- Original source annihilation is actual native chart annihilation,
using the constructed epimorphism rather than replacing the source. -/
theorem originalResidualChartMap_scalar_iff (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    originalResidualInclusion P valid atlas hA T ≫ (algebraUnderlyingFunctor T.base).map
        (quantityAmbientSectionsEquiv P valid atlas hA T hD q) = 0 ↔
      chartInclusion P valid atlas hA T c d ≫ (algebraUnderlyingFunctor T.base).map
        (quantityScalarLift P valid atlas hA T q) = 0 := by
  haveI := originalResidualChartMap_epi P valid atlas hA T c d hc hd
  rewrite [← originalResidualChartMap_inclusion P valid atlas hA T c d hc hd,
    Category.assoc, chartInclusionToAmbient_quantitySection]
  exact epi_composite_eq_zero_iff (originalResidualChartMap P valid atlas hA T c d hc hd) _

end SHIGURE.StackQuantities.ResidualOnStack
