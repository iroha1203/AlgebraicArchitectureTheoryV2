import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComposite
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeValidity

/-! # The comparison of the two tensor inputs in Definition 10.4

## Implementation notes

For a total symbol, a quantity or a domain frame, the same tensor
can be formed via the smaller expanded signature or via the larger
original signature. Both paths are compared before applying the given
primitive map. The output belongs to the expanded signature.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open TensorDomains
variable {σ τ : Signature.{u}} (n : SignatureNames σ τ) (A : Presentation S τ)
  {I : Type u} (f : I → σ.SortType)

/-- Reindex the ordered inputs on either path from the declaration to
the original model, keeping the same output and the same linear operation. -/
theorem primitive_path {x : List I} {y : List σ.SortType} {z : List τ.SortType}
    (h : x.map f = y) (k : x.map (n.onSort ∘ f) = z) (o : Sorts σ)
    (shape : (⟨(y.map Sum.inl).map (sortMap n), sortMap n o⟩ : Arity (Sorts τ)) =
      ⟨z.map Sum.inl, sortMap n o⟩)
    (q : tensorModules A.obj.carrier (z.map Sum.inl) ⟶ A.obj.carrier (sortMap n o)) :
    (atInputs f (fun s => carrier A (n.onSort s)) h).hom ≫
      (tensorModulesReindexIso Sum.inl (fun s => A.obj.carrier (sortMap n s)) y).hom ≫
      schemeOperationRestriction (sortMap n) A.obj.carrier (a := ⟨y.map Sum.inl,o⟩) shape q =
    (atInputs (n.onSort ∘ f) (carrier A) k).hom ≫
      (tensorModulesReindexIso Sum.inl A.obj.carrier z).hom ≫ q := by
  have p : (y.map Sum.inl).map (sortMap n) = z.map Sum.inl := congrArg Arity.inputs shape
  have t : x.map ((Sum.inl : τ.SortType → Sorts τ) ∘ n.onSort ∘ f) = z.map Sum.inl := by
    rw [← List.map_map, k]
  erw [operation_shape (sortMap n) A.obj.carrier ⟨y.map Sum.inl,o⟩ (z.map Sum.inl) p shape q,
    ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  apply congrArg (fun m => m ≫ q)
  rw [Category.assoc]
  exact (three_inputs f Sum.inl (sortMap n) A.obj.carrier h rfl p t).trans
    (atInputs_comp (n.onSort ∘ f) Sum.inl A.obj.carrier k rfl t).symm

end SHIGURE.TensorBridge
