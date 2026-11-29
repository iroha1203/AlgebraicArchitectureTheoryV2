import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarRestriction
import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraScalarPullback
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAmbientSections

/-! # Restriction of actual scalar quantity algebra sections

The original quantity restriction square supplies the scalar compatibility
of the raw symmetric algebra. The actual ambient reconstruction comparison
then yields its native module evaluation square on every structural arrow.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual raw symmetric extension of the original quantity family commutes with every scheme pullback. -/
theorem quantityScalarLift_restrict {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    SymmetricAlgebraSheaf.pullbackMap f.base ((P.quantitySheaf valid atlas hA).transition f) ≫
        quantityScalarLift P valid atlas hA T' (restrictOriginalQuantities P valid f q) =
      (pullbackAlgebra f.base).map (quantityScalarLift P valid atlas hA T q) ≫
        (SymmetricAlgebraSheaf.unitAlgebraPullbackIso f.base).hom := by
  exact SymmetricAlgebraSheaf.scalarLift_pullbackMap f.base
    ((P.quantitySheaf valid atlas hA).module T) ((P.quantitySheaf valid atlas hA).module T')
    ((P.quantitySheaf valid atlas hA).transition f)
    (quantityScalarMap P valid atlas hA T q)
    (quantityScalarMap P valid atlas hA T' (restrictOriginalQuantities P valid f q))
    (quantityScalarMap_restrict P valid atlas hA f q)

/-- Evaluation of the actual ambient quantity section respects the original native algebra-module transition. -/
theorem quantityAmbientSectionsValue_restrict {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (algebraModuleOnStack (P.symmetricAlgebra valid atlas hA)).transition f ≫
        (algebraUnderlyingFunctor T'.base).map
          (quantityAmbientSectionsEquiv P valid atlas hA T'
            (fun j => carrier_locallySplit_along valid.1 f j (hD j))
            (restrictOriginalQuantities P valid f q)) ≫
          (unitAlgebraUnderlyingIso T'.base).hom =
      (Scheme.Modules.pullback f.base).map
        ((algebraUnderlyingFunctor T.base).map
          (quantityAmbientSectionsEquiv P valid atlas hA T hD q) ≫
            (unitAlgebraUnderlyingIso T.base).hom) ≫
              (RealizationFamilies.unitModulePullbackIso f.base).hom := by
  rewrite [quantityAmbientSectionsEquiv_apply, quantityAmbientSectionsEquiv_apply]
  exact SymmetricAlgebraSheaf.scalarLift_family_pullback (P.quantitySheaf valid atlas hA)
    (P.quantitySheaf_quasiCoherent valid atlas hA)
    (P.quantitySheaf_cartesian valid atlas hA).1 (P.quantitySheaf_cartesian valid atlas hA).2 f
    (quantityScalarMap P valid atlas hA T q)
    (quantityScalarMap P valid atlas hA T' (restrictOriginalQuantities P valid f q))
    (quantityScalarMap_restrict P valid atlas hA f q)

end SHIGURE.StackQuantities.ResidualScalarEvaluation
