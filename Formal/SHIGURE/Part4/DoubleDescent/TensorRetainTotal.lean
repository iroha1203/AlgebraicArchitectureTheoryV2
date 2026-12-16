import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainPrimitive

/-! # Reading total tensor symbols on a declaration piece in Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

variable (h : V ≤ U)

/-- Actual restriction without reconstructing an ambient tensor. -/
def keep (S : Scheme.{u}) : Whole S U ⥤ Whole S V where
  obj A := ⟨(TensorDomains.retain (SheafBridge.inclusion h) S).obj A.obj,
    TensorDomains.valid_retain _ A.obj A.property⟩
  map f := ObjectProperty.homMk ((TensorDomains.retain (SheafBridge.inclusion h) S).map f.hom)
  map_id A := ObjectProperty.hom_ext _ ((TensorDomains.retain (SheafBridge.inclusion h) S).map_id A.obj)
  map_comp f g := ObjectProperty.hom_ext _
    ((TensorDomains.retain (SheafBridge.inclusion h) S).map_comp f.hom g.hom)

variable (A : Whole S U)

/-- Restricting the total operation retains its original value in its scope. -/
theorem keep_total (f : Total V) :
    (totalIso ((keep h S).obj A) f).hom ≫
      (TensorDomains.original ((keep h S).obj A).obj).obj.total f =
    (totalIso A ⟨f.val,h f.property⟩).hom ≫
      (TensorDomains.original A.obj).obj.total ⟨f.val,h f.property⟩ :=
  primitive_path (SheafBridge.inclusion h) A.obj (includeSort (inside f.property))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside f.property)).totalArity
      ⟨f.val, retained _⟩))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside (h f.property))).totalArity
      ⟨f.val, retained _⟩))
    (Sum.inl ((signature V).totalArity f).output)
    ((TensorDomains.expandedNames (SheafBridge.inclusion h)).totalArity (Sum.inl f))
    (A.obj.obj.total (Sum.inl ⟨f.val,h f.property⟩))

/-- Quantities use the same comparison of ordered inputs. -/
theorem keep_quantity (q : Quantity V) :
    (quantityIso ((keep h S).obj A) q).hom ≫
      (TensorDomains.original ((keep h S).obj A).obj).obj.quantity q =
    (quantityIso A ⟨q.val,h q.property⟩).hom ≫
      (TensorDomains.original A.obj).obj.quantity ⟨q.val,h q.property⟩ :=
  primitive_path (SheafBridge.inclusion h) A.obj (includeSort (inside q.property))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside q.property)).quantityArity
      ⟨q.val, retained _⟩))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside (h q.property))).quantityArity
      ⟨q.val, retained _⟩))
    (Sum.inl ((signature V).quantityArity q).output)
    ((TensorDomains.expandedNames (SheafBridge.inclusion h)).quantityArity q)
    (A.obj.obj.quantity ⟨q.val,h q.property⟩)

end SHIGURE.TensorBridge
