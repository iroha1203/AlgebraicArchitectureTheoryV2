import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclChange
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRank
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructureCore

/-! # Declaration descent of bounded polynomial operations and all linear maps

## Implementation notes

Impose rank at the declaration of the sort, and the degree bound at
the declaring symbol. Separate Law tests can then use these fields on
the closure of their references. The signature is the total and quantity
fragment of Proposition 7.9.
-/

noncomputable section
namespace SHIGURE.PolyDecl
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields

universe u
variable (S : Scheme.{u}) (P : PrimitivePresentation.{u})
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)

/-- The interpretations in their least declaration contexts. -/
def rules : Rules.{u,u+1,u,u+1} P (Bundle S)
  | .sort s => rank S (P := P) s (r s)
  | .total f => polynomial S (.total f)
      ((signature (scope (P := P) (.total f))).totalArity
        ⟨f, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩) (b.total f)
  | .relation v => isEmptyElim v
  | .partialOp v => isEmptyElim v
  | .quantity q => polynomial S (.quantity q)
      ((signature (scope (P := P) (.quantity q))).quantityArity
        ⟨q, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩) (b.quantity q)
  | .law l => emptyField (Bundle S) (.law l)

/-- No choice of bases occurs in the gluing of the interpretations. -/
def transport : Transport (rules S P r b) := by
  apply changes
  intro d
  cases d with
  | sort s => exact rankChange S (P := P) s (r s)
  | total f => exact polynomialChange S _ _ _
  | relation v => exact isEmptyElim v
  | partialOp v => exact isEmptyElim v
  | quantity q => exact polynomialChange S _ _ _
  | law l => exact emptyChange (Bundle S) (.law l)

/-- Theorem 10.3 for polynomial primitives in the declaration direction.
The morphisms of the descent category need not be invertible. -/
theorem isEquivalence {U : DeclarationContext P} (K : DeclarationCover U) :
    (comparison (rules S P r b) K).IsEquivalence :=
  DeclFields.isEquivalence (rules S P r b) K (transport S P r b)

end SHIGURE.PolyDecl
