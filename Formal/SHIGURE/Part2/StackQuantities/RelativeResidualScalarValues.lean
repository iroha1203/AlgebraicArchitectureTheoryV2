import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOnStack
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAmbientSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAnnihilationLocality
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarAlgebraRestriction

/-! # Actual scalar values of the original residual source

The scalar value is formed from the original generated inclusion and the
actual ambient section of the original quantity family. Its pullback uses
the original Cartesian source rather than a recomputed ideal image.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualOnStack ResidualAnnihilationLocality ResidualPieceSources
universe u

/-- Postcomposition with an actual invertible value comparison detects
vanishing before any concrete source is substituted. -/
private theorem postcompose_iso_eq_zero_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {M N V : C} (m : M ⟶ N) (e : N ≅ V) : m ≫ e.hom = 0 ↔ m = 0 := by
  constructor
  · intro h
    apply (cancel_mono e.hom).1
    simpa only [zero_comp] using h
  · rintro rfl
    exact zero_comp

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original quantity section has values in the actual unit module. -/
def quantityAmbientValue (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (residualAmbientFamily P valid atlas hA).module T ⟶ unitModule T.base :=
  (algebraUnderlyingFunctor T.base).map
    (quantityAmbientSectionsEquiv P valid atlas hA T hD q) ≫
      (unitAlgebraUnderlyingIso T.base).hom

/-- Actual residual values evaluate the entire original generated source. -/
def residualScalarValue (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (originalResidualModule P valid atlas hA).module T ⟶ unitModule T.base :=
  originalResidualInclusion P valid atlas hA T ≫ quantityAmbientValue P valid atlas hA T q

/-- The actual unit comparison does not change the original source-annihilation condition. -/
theorem residualScalarValue_eq_zero_iff (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    residualScalarValue P valid atlas hA T q = 0 ↔
      originalResidualInclusion P valid atlas hA T ≫ (algebraUnderlyingFunctor T.base).map
        (quantityAmbientSectionsEquiv P valid atlas hA T hD q) = 0 := by
  change originalResidualInclusion P valid atlas hA T ≫
    ((algebraUnderlyingFunctor T.base).map
      (quantityAmbientSectionsEquiv P valid atlas hA T hD q) ≫
        (unitAlgebraUnderlyingIso T.base).hom) = 0 ↔ _
  rewrite [← Category.assoc]
  exact postcompose_iso_eq_zero_iff _ (unitAlgebraUnderlyingIso T.base)

/-- Original residual-source annihilation pulls back through the actual
Cartesian source, including arbitrary nonflat test arrows. -/
theorem residualScalarValue_restrict_iff {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (Scheme.Modules.pullback f.base).map (residualScalarValue P valid atlas hA T q) = 0 ↔
      residualScalarValue P valid atlas hA T' (restrictOriginalQuantities P valid f q) = 0 := by
  let M : ModuleOnStackData F := originalResidualModule P valid atlas hA
  let E : ModuleOnStackData F := residualAmbientFamily P valid atlas hA
  letI : IsIso (M.transition f) := (originalResidualModule_properties P valid atlas hA).2.1 f
  have value : E.transition f ≫
      quantityAmbientValue P valid atlas hA T' (restrictOriginalQuantities P valid f q) =
        (Scheme.Modules.pullback f.base).map (quantityAmbientValue P valid atlas hA T q) ≫
          (RealizationFamilies.unitModulePullbackIso f.base).hom :=
    quantityAmbientSectionsValue_restrict P valid atlas hA f q
  exact annihilation_pullback_iff (Scheme.Modules.pullback f.base)
    (originalResidualInclusion P valid atlas hA T) (quantityAmbientValue P valid atlas hA T q)
    (originalResidualInclusion P valid atlas hA T')
    (quantityAmbientValue P valid atlas hA T' (restrictOriginalQuantities P valid f q))
    (M.transition f) (E.transition f) (RealizationFamilies.unitModulePullbackIso f.base).hom
    (originalResidualInclusion_natural P valid atlas hA f) value

end SHIGURE.StackQuantities.ResidualScalarEvaluation
