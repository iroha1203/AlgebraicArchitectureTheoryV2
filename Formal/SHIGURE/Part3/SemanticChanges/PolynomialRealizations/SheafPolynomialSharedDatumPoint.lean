import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedCarrierReplacement
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedDatumEquality

/-! # Refix an original polynomial model along an actual shared datum isomorphism -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory LocallyFreePolynomialModels

variable {X : Scheme.{u}} {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {T : PolynomialTheory.{u}} (names : Subsignature K T.obj.signature)
variable (A : LocallyFreePolynomialModels X T.obj) (data : SharedModels X K)
variable (e : (namedReduct (T := T) names.val).obj A ≅ data)

/-- Use the relation-free shared signature to read the given reduct isomorphism on module sheaves in
Construction 7.5. -/
local instance pointEmptyRelation : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The shared theory has no partial operations, so replacing named carriers requires only the
polynomial reduct data of Construction 7.5. -/
local instance pointEmptyPartial : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- At a named sort read the actual given isomorphism of module sheaves. -/
private def sharedSortIso (s : K.SortType) : A.str.carrier (names.val.onSort s) ≅ data.str.carrier s :=
  (SharedModels.carrierAt s).mapIso e

/-- The original model on precisely the requested shared carriers. -/
private def fixedTargetModel : LocallyFreePolynomialModels X T.obj :=
  replaceCarrierModel A (replacementCarriers names.val.onSort A.str.carrier data.str.carrier)
    (replacementCarrierIso names.val.onSort A.str.carrier data.str.carrier (sharedSortIso names A data e))

/-- The actual native isomorphism to the model on the replaced carriers. -/
private def fixedTargetIso : A ≅ fixedTargetModel names A data e :=
  replaceCarrierModelIso A (replacementCarriers names.val.onSort A.str.carrier data.str.carrier)
    (replacementCarrierIso names.val.onSort A.str.carrier data.str.carrier (sharedSortIso names A data e))

/-- The whole comparison of the new reduct with the independent requested datum. -/
private def targetReductIso : (namedReduct (T := T) names.val).obj (fixedTargetModel names A data e) ≅ data :=
  ((namedReduct (T := T) names.val).mapIso (fixedTargetIso names A data e)).symm ≪≫ e

/-- The actual reduct has the requested carrier family, including all named sorts. -/
private theorem targetReductCarriers :
    ((namedReduct (T := T) names.val).obj (fixedTargetModel names A data e)).str.carrier =
      data.str.carrier :=
  funext (replacementCarriers_named names.val.onSort names.property.1 A.str.carrier data.str.carrier)

/-- The original datum comparison glues to the new reduct by the actual carrier equality transports. -/
private theorem targetReductIso_onSort (s : K.SortType) :
    (targetReductIso names A data e).hom.hom.onSort s =
      eqToHom (congrFun (targetReductCarriers names A data e) s) := by
  let i := replacementCarrierIso names.val.onSort A.str.carrier data.str.carrier (sharedSortIso names A data e)
  let cast := eqToIso (replacementCarriers_named names.val.onSort names.property.1
    A.str.carrier data.str.carrier s)
  have comparison : i (names.val.onSort s) ≪≫ cast = sharedSortIso names A data e s :=
    replacementCarrierIso_named names.val.onSort names.property.1 A.str.carrier data.str.carrier
      (sharedSortIso names A data e) s
  have readout : (i (names.val.onSort s)).symm ≪≫ sharedSortIso names A data e s = cast := by
    rw [← comparison]
    exact Iso.symm_self_id_assoc _ _
  exact congrArg Iso.hom readout

/-- An arbitrary actual isomorphism of the shared data gives a model in the
strict target fiber and an original whole model comparison over that exact iso. -/
def replaceNamedDatumPoint :
    Σ B : (namedReduct (T := T) names.val).Fiber data,
      {u : A ≅ B.val // (namedReduct (T := T) names.val).map u.hom ≫ eqToHom B.property = e.hom} := by
  let p : LocallyFreePolynomialModels X T.obj ⥤ SharedModels X K := namedReduct (T := T) names.val
  let h := SharedModels.hom_eq_carrierCast (targetReductCarriers names A data e)
    (targetReductIso names A data e).hom (targetReductIso_onSort names A data e)
  let B : p.Fiber data := ⟨fixedTargetModel names A data e, h.choose⟩
  refine ⟨B, fixedTargetIso names A data e, ?_⟩
  change p.map (fixedTargetIso names A data e).hom ≫ eqToHom h.choose = e.hom
  rw [← h.choose_spec]
  exact Iso.hom_inv_id_assoc (p.mapIso (fixedTargetIso names A data e)) _

end SHIGURE.PolynomialRealizations.FixedShared
