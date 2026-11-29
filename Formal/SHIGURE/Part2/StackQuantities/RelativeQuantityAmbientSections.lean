import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAmbient
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarEvaluation

/-! # Original quantities and actual ambient algebra sections

The native coproduct and symmetric algebra universal properties identify
original quantity maps with sections of the reconstructed ambient algebra.
The comparison retains the actual scalar evaluation on every chart.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources
universe u

/-- Cancellation API for `chartInclusionToAmbient_quantitySection`: applying
the underlying-module functor removes the ambient algebra comparison and its inverse. -/
private theorem algebraIso_composite_cancel {X : Scheme.{u}} (C D H : Under X.sheaf)
    (e : C ≅ D) {M : X.Modules} (m : M ⟶ algebraUnderlyingModule D) (s : D ⟶ H) :
    (m ≫ (algebraUnderlyingFunctor X).map e.inv) ≫
        (algebraUnderlyingFunctor X).map (e.hom ≫ s) =
      m ≫ (algebraUnderlyingFunctor X).map s := by
  rewrite [Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp, e.inv_hom_id_assoc]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The reconstructed ambient algebra recovers the actual native symmetric algebra. -/
def quantityAmbientIso (T : CoGrothendieck F) :
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf ≅
      SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T) :=
  (P.quantitySheaf valid atlas hA).symmetricAlgebra_sheafIso
    (P.quantitySheaf_quasiCoherent valid atlas hA) (P.quantitySheaf_cartesian valid atlas hA).1
    (P.quantitySheaf_cartesian valid atlas hA).2 T

/-- Original quantity families are exactly sections of the actual ambient
algebra, before imposing any Law or annihilation condition. -/
def quantityAmbientSectionsEquiv (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) :
    OriginalQuantitiesWithValues P T hD (unitModule T.base) ≃
      (P.symmetricAlgebra valid atlas hA).sections T.fiber :=
  (originalQuantityCoproductHomEquiv P T hD (unitModule T.base)).symm.trans
    ((SymmetricAlgebraSheaf.scalarHomEquiv ((P.quantitySheaf valid atlas hA).module T)).symm.trans
      (quantityAmbientIso P valid atlas hA T).symm.homFromEquiv)

/-- The actual section is the original scalar extension through the ambient reconstruction. -/
theorem quantityAmbientSectionsEquiv_apply (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    quantityAmbientSectionsEquiv P valid atlas hA T hD q =
      (quantityAmbientIso P valid atlas hA T).hom ≫ quantityScalarLift P valid atlas hA T q := rfl

/-- Recovering the native algebra removes exactly the actual reconstruction comparison. -/
theorem quantityAmbientSectionsEquiv_native (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (quantityAmbientIso P valid atlas hA T).inv ≫
        quantityAmbientSectionsEquiv P valid atlas hA T hD q =
      quantityScalarLift P valid atlas hA T q := by
  rewrite [quantityAmbientSectionsEquiv_apply]
  exact Iso.inv_hom_id_assoc _ _

/-- Chart annihilation of an actual ambient section is its original native scalar evaluation. -/
theorem chartInclusionToAmbient_quantitySection (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    chartInclusionToAmbient P valid atlas hA T c d ≫ (algebraUnderlyingFunctor T.base).map
        (quantityAmbientSectionsEquiv P valid atlas hA T hD q) =
      chartInclusion P valid atlas hA T c d ≫ (algebraUnderlyingFunctor T.base).map
        (quantityScalarLift P valid atlas hA T q) := by
  exact algebraIso_composite_cancel _ _ _ (quantityAmbientIso P valid atlas hA T)
    (chartInclusion P valid atlas hA T c d) (quantityScalarLift P valid atlas hA T q)

end SHIGURE.StackQuantities.ResidualScalarEvaluation
