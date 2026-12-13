import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedModulePullbackCoherence

/-! # Carrier composition and equality transport for shared data -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {W X Y Z : Scheme.{u}} (data : SharedModels X K)

/-- The shared theory inherits the absence of relations needed to read polynomial map composition on
carriers in Proposition 7.9(4). -/
local instance rootedEmptyTheoryRelIsEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- With no shared partial declarations, the polynomial theory supports carrier transport along
pullback equalities in Proposition 7.9(4). -/
local instance rootedEmptyTheoryPartialIsEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- Composition of shared maps is composition on the original carrier. -/
theorem rootedSharedCompOnSort {A B C : SharedModels Y K} (a : A ⟶ B) (b : B ⟶ C)
    (s : K.SortType) : (a ≫ b).hom.onSort s = a.hom.onSort s ≫ b.hom.onSort s :=
  rfl

/-- The original equality transport of a shared pullback reads the equality
transport of its carrier. -/
theorem sharedPullbackCastOnSort {f g : Y ⟶ X} (same : f = g) (s : K.SortType) :
    (eqToHom (congrArg (fun q => (SharedModels.pullback q).obj data) same)).hom.onSort s =
      (Scheme.Modules.pullbackCongr same).hom.app (data.str.carrier s) :=
  (SharedModels.eqToHom_onSort (congrArg (fun q => (SharedModels.pullback q).obj data) same) s).trans
    (modulePullbackCongr_app same (data.str.carrier s)).symm

end SHIGURE.PolynomialRealizations.FixedShared
