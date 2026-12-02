import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveReducts
import Formal.SHIGURE.Part3.SemanticChanges.AmbientPredicateExamples

/-!
# Examples for actual named primitive reducts

A unary relation distinguishes directional preservation from a common
reference identification. A Boolean coordinate change gives a nonidentity
map between two identifications with the same reference.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges

namespace ReferencedPrimitiveExamples

open FixedRelationRepresentativeExample

/-- A singleton carrying the full unary relation. -/
def fullUnary : Structure signature :=
  { AmbientPredicateExamples.emptyRelation with relation := fun _ => Set.univ }

/-- The one directional preservation map exists from the empty to the full relation. -/
def emptyToFull : AmbientPredicateExamples.emptyRelation ⟶ fullUnary where
  onSort _ := id
  total_comm f := nomatch f
  quantity_comm q := nomatch q
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  relation_mem _ _ _ := Set.mem_univ _

/-- The two structures cannot both identify their actual reduct with one reference. -/
theorem no_shared_unary_reference (M : Structure signature)
    (e : AmbientPredicateExamples.emptyRelation ≅ M) (f : fullUnary ≅ M) : False := by
  let g : StructureMap fullUnary AmbientPredicateExamples.emptyRelation := (f ≪≫ e.symm).hom
  let x : Assignment fullUnary.carrier [()] := .cons () .empty
  exact g.relation_mem () x (Set.mem_univ _)

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- The change of reference coordinates can actually exchange two carrier elements. -/
theorem nonidentity_reference :
    (ReferencedPrimitiveModel.identify (ReferencedPrimitiveModel.withCoordinates flip.toIso)
      (ReferencedPrimitiveModel.withCoordinates (Iso.refl Bool))).hom false = true := rfl

end ReferencedPrimitiveExamples

end SHIGURE.SemanticChanges
