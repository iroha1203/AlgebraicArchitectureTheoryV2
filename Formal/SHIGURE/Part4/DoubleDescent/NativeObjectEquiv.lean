import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectTransport

/-!
# Local comparison for native models in Theorem 10.3

## Implementation notes

The equivalence `e` reads a common carrier in local coordinates. Its inverse
gives the identification φ of the declaration descent proof. Using this
inverse explicitly keeps the action on each sort available for overlap
calculations. A choice of preimages from surjectivity would hide that formula.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (A : Models U) (X : P.signature.SortType → Type u)
  (e : ∀ s, Declaration.sort s ∈ U.declarations → X s ≃ A.obj.carrier s)

/-- Write a local value in the common coordinates of its retained sort. -/
def writeCarrier : CarrierMap U A.obj.carrier (selectedCarrier U X) :=
  fun s hs y => cast (selectedCarrier_kept X hs).symm ((e s hs).symm y)

/-- Reading a value written in common coordinates recovers its local value. -/
theorem readCarrier_writeCarrier (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ U.declarations) (y : A.obj.carrier s) :
    readCarrier A X e s hs (writeCarrier A X e s hs y) = y :=
  ((Equiv.cast (selectedCarrier_kept X hs)).trans (e s hs)).apply_symm_apply y

/-- The inverse change of coordinates recovers relations, domains and graphs together. -/
theorem pullback_writeCarrier :
    (transported A X e).obj.evaluation.pullback (le_refl U) (writeCarrier A X e) =
      A.obj.evaluation := by
  change (A.obj.evaluation.pullback (le_refl U) (readCarrier A X e)).pullback
    (le_refl U) (writeCarrier A X e) = _
  rw [RestrictedEvaluation.pullback_comp]
  refine (RestrictedEvaluation.pullback_congr _ _ ?_).trans A.obj.evaluation.pullback_id
  exact readCarrier_writeCarrier A X e

/-- The local identification φ preserves all three kinds of primitive facts. -/
def backward : A ⟶ transported A X e :=
  ObjectProperty.homMk (show ContextStructure.Hom A.obj (transported A X e).obj from
    { onSort := writeCarrier A X e
      relation_mem := by
        intro r hr v p
        rw [← pullback_writeCarrier A X e] at p
        exact p
      domain_mem := by
        intro r hr v p
        rw [← pullback_writeCarrier A X e] at p
        exact p
      graph_mem := by
        intro r hr v y p
        rw [← pullback_writeCarrier A X e] at p
        exact p })

/-- The local comparison in Theorem 10.3 identifies the transported model with the original. -/
def transportIso : transported A X e ≅ A where
  hom := forward A X e
  inv := backward A X e
  hom_inv_id := by
    apply Models.hom_ext
    intro s hs x
    exact ((Equiv.cast (selectedCarrier_kept X hs)).trans (e s hs)).symm_apply_apply x
  inv_hom_id := by
    apply Models.hom_ext
    exact readCarrier_writeCarrier A X e

/-- On a retained sort the comparison reads the selected carrier in local coordinates. -/
@[simp] theorem transportIso_hom_onSort (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ U.declarations) (x : (transported A X e).obj.carrier s) :
    Models.onSort (transportIso A X e).hom s hs x = readCarrier A X e s hs x :=
  rfl

/-- On a retained sort the inverse comparison applies φ and enters the selected carrier. -/
@[simp] theorem transportIso_inv_onSort (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ U.declarations) (y : A.obj.carrier s) :
    Models.onSort (transportIso A X e).inv s hs y =
      cast (selectedCarrier_kept X hs).symm ((e s hs).symm y) :=
  rfl

end SHIGURE.Inclusion.Native
