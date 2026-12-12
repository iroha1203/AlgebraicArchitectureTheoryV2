import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedModulePullbackCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Forward coherence of the original polynomial pullback comparisons -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SchemeDescent LocallyFreePolynomialModels

variable {W X Y Z : Scheme.{u}}
variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Three native pullbacks compare by the original module associativity law.
API for totalCoefficientTower in Construction 7.4. Setting 7.1 in the
polynomial mode gives sortwise module pullback and only total operations. -/
theorem nativePullback_assoc (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z)
    (A : LocallyFreePolynomialModels X T) :
    (pullbackFunctor h).map ((pullbackComp f g).hom.app A) ≫ (pullbackComp (g ≫ f) h).hom.app A =
      (pullbackComp g h).hom.app (A.pullback f) ≫ (pullbackComp f (h ≫ g)).hom.app A ≫
        eqToHom (congrArg (fun q => A.pullback q) (Category.assoc h g f)) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [LocallyFreePolynomialModels.comp_onSort, pullbackComp_hom_onSort]
  exact modulePullback_assoc_hom h g f (A.str.carrier s)

/-- A tower beginning with identity is the pullback of the native unit.
API for totalCoefficientTower in Construction 7.4. Setting 7.1 in the
polynomial mode gives sortwise module pullback and only total operations. -/
theorem nativePullback_leftUnit (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T) :
    (pullbackComp (𝟙 X) f).hom.app A ≫
        eqToHom (congrArg (fun q => A.pullback q) (Category.comp_id f)) =
      (pullbackFunctor f).map ((pullbackId X).hom.app A) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [LocallyFreePolynomialModels.comp_onSort, pullbackComp_hom_onSort]
  exact (modulePullback_mapId_hom f (A.str.carrier s)).symm

/-- A tower ending with identity is the native unit on the pulled model.
API for totalCoefficientTower in Construction 7.4. Setting 7.1 in the
polynomial mode gives sortwise module pullback and only total operations. -/
theorem nativePullback_rightUnit (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T) :
    (pullbackComp f (𝟙 Y)).hom.app A ≫
        eqToHom (congrArg (fun q => A.pullback q) (Category.id_comp f)) =
      (pullbackId Y).hom.app (A.pullback f) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [LocallyFreePolynomialModels.comp_onSort, pullbackComp_hom_onSort]
  exact modulePullback_atId_hom f (A.str.carrier s)

end SHIGURE.PolynomialRealizations.FixedShared
