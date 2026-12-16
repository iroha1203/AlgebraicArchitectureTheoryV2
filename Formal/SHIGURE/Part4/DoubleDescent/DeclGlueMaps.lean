import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsInverse

/-! # Arrows between arbitrary glued interpretations in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P}
  {K : DeclarationCover U} {D E : Inclusion.Data (presheaf R) K.piece}
  (M : Transport R) (m : D ⟶ E)

/-- The recovered map between the chosen global objects. -/
def globalMap (K : DeclarationCover U) {D E : Inclusion.Data (presheaf R) K.piece}
    (M : Transport R) (m : D ⟶ E) :
    global R K D M ⟶ global R K E M :=
  assemble R K ((effective R K D M).hom ≫ m ≫ (effective R K E M).inv)

/-- The identification with each patch intertwines the given and recovered arrows. -/
theorem globalMap_app (i : K.Index) :
    (res R (K.subset i)).map (globalMap K M m) ≫ (patch R K E M i).hom =
      (patch R K D M i).hom ≫ m.app i := by
  unfold globalMap
  rw [assemble_piece]
  change ((patch R K D M i).hom ≫ m.app i ≫ (patch R K E M i).inv) ≫
    (patch R K E M i).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- There is only one lifted arrow between the chosen representatives
once the patch isomorphisms are fixed. -/
theorem globalMap_unique (f : global R K D M ⟶ global R K E M)
    (h : ∀ i, (res R (K.subset i)).map f ≫ (patch R K E M i).hom =
      (patch R K D M i).hom ≫ m.app i) :
    f = globalMap K M m := by
  apply (comparison R K).map_injective
  apply Inclusion.Data.ext
  intro i
  exact (cancel_mono (patch R K E M i).hom).mp ((h i).trans (globalMap_app M m i).symm)

/-- The local isomorphism criterion still applies with the prescribed identifications. -/
theorem globalMap_isIso_iff : IsIso (globalMap K M m) ↔ ∀ i, IsIso (m.app i) := by
  rw [isIso_iff R K]
  apply forall_congr'
  intro i
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (globalMap_app M m i).symm
  · intro h
    exact IsIso.of_isIso_fac_right (globalMap_app M m i)

end SHIGURE.DeclFields
