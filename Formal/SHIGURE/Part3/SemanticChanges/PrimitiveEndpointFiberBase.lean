import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Specified endpoints of primitive changes

The actual two-fiber retains the two endpoint identifications as data. The
strict Hom readout transports the primitive model arrow by those specified
isomorphisms; it does not forget them by taking a full subcategory.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {S T : Theory.{u}}

/-- The specified-endpoint two-fiber of all primitive changes and comparisons. -/
abbrev PrimitiveEndpointFiber (u : Interpretation S T) (A : Model S) (B : Model T) :=
  EndpointFiber (primitiveEndpoints u) (Core.mk A, Core.mk B)

variable {u : Interpretation S T} {A : Model S} {B : Model T}

/-- Read the supplied source identification from the actual two-fiber. -/
def primitiveSourceIdentification (D : PrimitiveEndpointFiber u A B) : D.fst.source ≅ A :=
  D.iso.hom.1.iso

/-- Read the supplied target identification from the actual two-fiber. -/
def primitiveTargetIdentification (D : PrimitiveEndpointFiber u A B) : D.fst.target ≅ B :=
  D.iso.hom.2.iso

/-- Transport the original model arrow using both specified identifications. -/
noncomputable def strictPrimitiveHom (D : PrimitiveEndpointFiber u A B) :
    A ⟶ u.pullback.obj B :=
  (primitiveSourceIdentification D).inv ≫ D.fst.comparison.toModelHom ≫
    u.pullback.map (primitiveTargetIdentification D).hom

/-- The strictified arrow still reads the original primitive carrier functions. -/
theorem strictPrimitiveHom_apply (D : PrimitiveEndpointFiber u A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (strictPrimitiveHom D).hom.onSort s x =
      (primitiveTargetIdentification D).hom.hom.onSort (u.onSort s)
        (D.fst.comparison.onSort s ((primitiveSourceIdentification D).inv.hom.onSort s x)) := by
  simp only [strictPrimitiveHom, Model.comp_apply, PrimitiveModelMap.toModelHom_apply,
    Interpretation.pullback_map_apply]

end SHIGURE.SemanticChanges
