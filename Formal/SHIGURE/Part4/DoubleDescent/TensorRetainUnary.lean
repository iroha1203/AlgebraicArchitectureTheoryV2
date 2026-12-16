import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainTotal

/-! # Unary maps on retained tensor domains in Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open TensorDomains
variable (h : V ≤ U) (A : Whole S U)

/-- Reindexing a single input and keeping the same output preserves
the original linear map before the right unit comparison. -/
private theorem singleton {I J : Type u} (f : I → J) (E : J → S.Modules)
    (i o : I) (shape : (⟨[i].map f, f o⟩ : Arity J) = ⟨[f i], f o⟩)
    (q : tensorModules E [f i] ⟶ E (f o)) :
    schemeOperationRestriction f E (a := ⟨[i],o⟩) shape q = q := by
  change tensorModuleMap (𝟙 (E (f i))) (𝟙 (unitModule S)) ≫ q = q
  rw [tensorModuleMap_id]
  exact Category.id_comp _

/-- Keep the map into the same ambient module. -/
theorem keep_embed (d : Slot (signature V)) :
    embed ((keep h S).obj A).obj d =
      embed A.obj (slotMap (SheafBridge.inclusion h) d) := by
  let n := SheafBridge.inclusion h
  let i : Sorts (signature V) := .inr (.inr d)
  let o : Sorts (signature V) := .inr (.inl d)
  let q := A.obj.obj.total (DomainCover.includeDomain (signature U) (slotMap n d))
  exact congrArg (fun m => (tensorModuleRightUnit
    (TensorDomains.domain A.obj (slotMap n d))).inv ≫ m)
    (singleton (sortMap n) A.obj.obj.carrier i o
      ((expandedNames n).totalArity (DomainCover.includeDomain (signature V) d)) q)

/-- A partial operation is still evaluated on the very same domain. -/
theorem keep_value (p : Partial V) :
    value ((keep h S).obj A).obj p = value A.obj ⟨p.val,h p.property⟩ := by
  let n := SheafBridge.inclusion h
  let i : Sorts (signature V) := .inr (.inr (.inr p))
  let o : Sorts (signature V) := .inl ((signature V).partialArity p).output
  let t : Symbols (signature V) := .inr (.inr (.inr p))
  let q := A.obj.obj.total (symbolMap n t)
  exact congrArg (fun m => (tensorModuleRightUnit
    (TensorDomains.domain A.obj (.inr (n.onPartial p)))).inv ≫ m)
    (singleton (sortMap n) A.obj.obj.carrier i o ((expandedNames n).totalArity t) q)

end SHIGURE.TensorBridge
