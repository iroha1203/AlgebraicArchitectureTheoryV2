import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclChange
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueMaps

/-! # Tensor structures with domains in Theorem 10.3

## Implementation notes

Use the least closed context of each primitive so that restriction to a
smaller presentation acts literally on retained fields. Sorts already
give the carriers. Written Laws impose properties of the resulting models.
-/

noncomputable section
namespace SHIGURE.TensorDecl
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields
open scoped ZeroObject

universe u

variable (S : Scheme.{u})
variable (P : PrimitivePresentation.{u})

/-- The primitive fields of Setting 10.1 at their declared profiles.
Quantities use the same multilinear semantics as total operations. -/
def rules : Rules.{u,u+1,u,u+1} P (QC S)
  | .sort s => emptyField (QC S) (.sort s)
  | .total f => total S (.total f)
      ((signature (scope (P := P) (.total f))).totalArity
        ⟨f, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩)
  | .relation r => relation S (.relation r)
      ((signature (scope (P := P) (.relation r))).relInputs
        ⟨r, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩)
  | .partialOp p => partialOp S (.partialOp p)
      ((signature (scope (P := P) (.partialOp p))).partialArity
        ⟨p, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩)
  | .quantity q => total S (.quantity q)
      ((signature (scope (P := P) (.quantity q))).quantityArity
        ⟨q, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩)
  | .law l => emptyField (QC S) (.law l)

/-- The sort identifications of Theorem 10.3 act on every primitive
interpretation, including the value on the specified partial domain. -/
def transport : Transport (rules S P) := by
  apply changes
  intro d
  cases d with
  | sort s => exact emptyChange (QC S) (.sort s)
  | total f => exact raiseChange S _ (arrowChange _ _ _)
  | relation r => exact guardedChange S _ _ _
  | partialOp p => exact guardedChange S _ _ _
  | quantity q => exact raiseChange S _ (arrowChange _ _ _)
  | law l => exact emptyChange (QC S) (.law l)

/-- Theorem 10.3 for primitive tensor data in the declaration direction.
Every closed declaration cover gives effective descent with all structure maps. -/
theorem isEquivalence {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    (K : DeclarationCover U) : (comparison (rules S P) K).IsEquivalence :=
  DeclFields.isEquivalence (rules S P) K (transport S P)

end SHIGURE.TensorDecl
