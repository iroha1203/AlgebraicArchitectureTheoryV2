import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclMove
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective

/-! # Declaration descent of primitive sheaf interpretations in Theorem 10.3

## Implementation notes

The selected signature of the closure of a symbol keeps its ordered input
positions, including repetitions. Using the ambient signature would require
carriers for sorts missing from a patch. Under a tuple isomorphism we compute
the image of a relation by pulling back along the inverse, just as for a partial
domain. This avoids choosing representatives of an image sheaf.

Sorts already have carriers in `DeclFields.Model`. Laws are tested on those
models separately, so neither kind of declaration contributes a further
primitive value.
-/

noncomputable section
namespace SHIGURE.SheafDecl
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected DeclFields

universe u
variable (S : Scheme.{u})

/-- A relation in Setting 10.1 moves with its tuple of input sheaves.
Both directions preserve membership in the corresponding subsheaf. -/
def relationChange {P : PrimitivePresentation.{u}} (d : Declaration P)
    (Γ : List (SortName (scope d))) : Change (relation S d Γ) where
  move e p := SheafPredicate.preimage p ((tuples S Γ).mapIso (slotsIso e)).inv
  forward e p := le_preimage_inv_hom ((tuples S Γ).mapIso (slotsIso e)) p
  backward _ _ := le_rfl

variable (P : PrimitivePresentation.{u})

/-- The primitive fields of Setting 10.1 at their declared profiles.
Quantities use the same sheaf morphism semantics as total operations. -/
def rules : Rules.{u,u+1,u+1,u+1} P (ZariskiSheaf S)
  | .sort s => emptyField (ZariskiSheaf S) (.sort s)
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
  | .law l => emptyField (ZariskiSheaf S) (.law l)

/-- The sort identifications of Theorem 10.3 act on every primitive
interpretation, including the value on the specified partial domain. -/
def transport : Transport (rules S P) := by
  apply changes
  intro d
  cases d with
  | sort s => exact emptyChange (ZariskiSheaf S) (.sort s)
  | total f => exact totalChange S (.total f) _
  | relation r => exact relationChange S (.relation r) _
  | partialOp p => exact partialChange S (.partialOp p) _
  | quantity q => exact totalChange S (.quantity q) _
  | law l => exact emptyChange (ZariskiSheaf S) (.law l)

/-- Theorem 10.3 for primitive sheaf data in the declaration direction.
Every closed declaration cover gives effective descent with all structure maps. -/
theorem isEquivalence {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    (K : DeclarationCover U) : (comparison (rules S P) K).IsEquivalence :=
  DeclFields.isEquivalence (rules S P) K (transport S P)

end SHIGURE.SheafDecl
