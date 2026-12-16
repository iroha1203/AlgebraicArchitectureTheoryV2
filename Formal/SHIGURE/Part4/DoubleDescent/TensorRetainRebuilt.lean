import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainFields
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportRestriction

/-! # Agreement with the tensor restriction of Theorem 10.3

## Implementation notes

The earlier restriction rebuilds a standard ambient module. The one
used in Definition 10.4 keeps the chosen ambient copy. Compare them
in the original category using the fully faithful reading of fields.
The marking on every retained sort is the identity.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

variable (h : V ≤ U)

/-- Reading the two reducts gives the same functor on declaration fields. -/
theorem keep_rebuilt (S : Scheme.{u}) :
    keep h S ⋙ fields S V = TensorSupport.restriction S h ⋙ fields S V :=
  (keep_fields S h).trans (TensorSupport.restriction_fields S h).symm

/-- The isomorphism of both versions is natural in every tensor model map. -/
def rebuiltIso (S : Scheme.{u}) : keep h S ≅ TensorSupport.restriction S h :=
  letI := fields_isEquivalence S V
  ((Functor.whiskeringRight (Whole S U) (Whole S V) (LocalData S V)).obj (fields S V)).preimageIso
    (eqToIso (keep_rebuilt h S))

/-- On the original sorts this comparison keeps the prescribed identifications. -/
theorem rebuilt_fixed (A : Whole S U) (s : SortName V) :
    ((rebuiltIso h S).hom.app A).hom.hom.onSort (Sum.inl s) =
      𝟙 (TensorDomains.carrier A.obj (includeSort h s)) := by
  letI := fields_isEquivalence S V
  let G := (Functor.whiskeringRight (Whole S U) (Whole S V) (LocalData S V)).obj (fields S V)
  have k : G.map (rebuiltIso h S).hom = eqToHom (keep_rebuilt h S) :=
    G.map_preimage (X := keep h S) (Y := TensorSupport.restriction S h) _
  let π := atSort (R := rules S P) (U := V) s.val s.property ⋙
    ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  have t := congrArg (fun m => π.map (m.app A)) k
  dsimp only at t
  rw [eqToHom_app, eqToHom_map] at t
  exact t

end SHIGURE.TensorBridge
