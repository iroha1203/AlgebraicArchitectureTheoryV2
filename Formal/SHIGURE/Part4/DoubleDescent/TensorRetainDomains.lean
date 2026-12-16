import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainFrames

/-! # Retained submodules in the declaration coordinates of Definition 10.4

## Implementation notes

Cancel the composite of the input identification and the original frame.
The two maps into the ambient copy are the same embedding on the original
domain. This proves equality of the inclusions before passing to subobjects.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open TensorDomains
variable (h : V ≤ U) (A : Whole S U)

/-- On the source of a declaration, identifying the ambient module
on either path gives the same linear inclusion of the retained domain. -/
theorem keep_inclusion (d : Slot (signature V)) {I : S.Modules}
    (e : I ≅ tensorModules (carrier ((keep h S).obj A).obj) (inputs (signature V) d))
    (g : I ≅ tensorModules (carrier A.obj)
      (inputs (signature U) (slotMap (SheafBridge.inclusion h) d)))
    (k : e.hom ≫ frame ((keep h S).obj A).obj d =
      g.hom ≫ frame A.obj (slotMap (SheafBridge.inclusion h) d)) :
    TensorDomains.inclusion ((keep h S).obj A) d ≫ e.inv =
      TensorDomains.inclusion A (slotMap (SheafBridge.inclusion h) d) ≫ g.inv := by
  let t := slotMap (SheafBridge.inclusion h) d
  letI := (A.property t).1
  apply (cancel_mono (g.hom ≫ frame A.obj t)).mp
  rw [Category.assoc, Category.assoc, g.inv_hom_id_assoc, inclusion_to_ambient]
  change _ ≫ _ ≫ g.hom ≫ frame A.obj (slotMap (SheafBridge.inclusion h) d) = _
  rw [← k, e.inv_hom_id_assoc, inclusion_to_ambient]
  exact keep_embed h A d

end SHIGURE.TensorBridge
