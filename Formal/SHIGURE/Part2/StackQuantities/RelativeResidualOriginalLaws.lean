import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalChartImages
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualScalarValues
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLocalLawCharts

/-! # Original Law semantics of the constructed residual source

The independent original Laws are compared with the actual full source.
For the reverse implication, an actual fppf cover with local original Law
charts detects zero; a global splitting on the test is never requested.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources ResidualScalarEvaluation ResidualChartSemantics
open ResidualLocalLawCharts ResidualAnnihilationLocality
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The independently specified original Laws hold exactly when actual
scalar evaluation annihilates the whole original generated source. -/
theorem originalLawsHold_iff_residualScalarValue_eq_zero (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    OriginalLawsHold P valid T q ↔ residualScalarValue P valid atlas hA T q = 0 := by
  constructor
  · intro laws
    apply moduleHom_eq_zero_of_fppf_pullbacks (residualScalarValue P valid atlas hA T q)
      ((originalResidualModule_properties P valid atlas hA).1 T)
      (RealizationFamilies.unitModule_isQuasiCoherent T.base) (localCover P atlas hA T)
    intro z
    let Tz : CoGrothendieck F := localTest P atlas hA T z
    let fz : Tz ⟶ T := localArrow P atlas hA T z
    let c : CommonSplittingChart B Tz := localChart P valid atlas hA T z
    let d : CommonLawSplittingChart P Tz c := localLawChart P valid atlas hA T z
    have hc : c.PreservesOperations := localChart_preservesOperations P valid atlas hA T z
    have hd : d.PreservesInputs := localLawChart_preservesInputs P valid atlas hA T z
    have chartZero : chartInclusion P valid atlas hA Tz c d ≫
        (algebraUnderlyingFunctor Tz.base).map
          (quantityScalarLift P valid atlas hA Tz (restrictOriginalQuantities P valid fz q)) = 0 := by
      apply (chartInclusion_scalarLift_eq_zero_iff P valid atlas hA Tz c d _).mpr
      intro U
      exact laws Tz fz c d U hc hd
    have sourceZero := (originalResidualChartMap_scalar_iff P valid atlas hA Tz c d hc hd _).mpr chartZero
    have valueZero := (residualScalarValue_eq_zero_iff P valid atlas hA Tz _).mpr sourceZero
    exact (residualScalarValue_restrict_iff P valid atlas hA fz q).mpr valueZero
  · intro sourceZero
    apply (originalLawsHold_iff_chartInclusion_scalarLift_eq_zero P valid atlas hA T q).mpr
    intro T' f c d hc hd
    have pullbackZero : (Scheme.Modules.pullback f.base).map
        (residualScalarValue P valid atlas hA T q) = 0 := by
      rewrite [sourceZero]
      simp only [Functor.map_zero]
    have valueZero := (residualScalarValue_restrict_iff P valid atlas hA f q).mp pullbackZero
    have inclusionZero := (residualScalarValue_eq_zero_iff P valid atlas hA T' _).mp valueZero
    exact (originalResidualChartMap_scalar_iff P valid atlas hA T' c d hc hd _).mp inclusionZero

/-- The independent original Laws are exactly the annihilation condition
used by the actual quotient universal property. -/
theorem originalLawsHold_iff_originalResidualInclusion_eq_zero (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    OriginalLawsHold P valid T q ↔
      originalResidualInclusion P valid atlas hA T ≫ (algebraUnderlyingFunctor T.base).map
        (quantityAmbientSectionsEquiv P valid atlas hA T hD q) = 0 :=
  (originalLawsHold_iff_residualScalarValue_eq_zero P valid atlas hA T q).trans
    (residualScalarValue_eq_zero_iff P valid atlas hA T q)

end SHIGURE.StackQuantities.ResidualOnStack
