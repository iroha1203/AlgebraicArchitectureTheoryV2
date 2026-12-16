import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeTests

/-! # All polynomial morphisms under declaration decomposition

## Implementation notes

For Theorem 10.3 the coefficient and declaration categories use the same
linear maps at each retained sort. We compare their preservation equations
on every test scheme. Restricting to bundle isomorphisms would lose the
noninvertible arrows required by the theorem.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory PolynomialRealizations
  DeclarationContext.Selected DeclFields

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  {A B : Whole r b S U}

/-- View the sort components of a coefficient arrow as maps of the bundles in `decompose`. -/
abbrev maps (f : A ⟶ B) : Maps (decompose A).carrier (decompose B).carrier :=
  fun s h => ObjectProperty.homMk (f.onSort ⟨s, h⟩)

/-- Read the primitive squares of Proposition 7.9 in each declaration's own scope. -/
def readHom (f : A ⟶ B) : decompose A ⟶ decompose B where
  app := maps f
  pres d h := by
    cases d with
    | sort _ => trivial
    | law _ => trivial
    | total t =>
      exact (total_iff (A := A) (B := B) (maps f) ⟨t, h⟩).mpr
        (f.total_naturalMap_square ⟨t, h⟩)
    | quantity q =>
      exact (quantity_iff (A := A) (B := B) (maps f) ⟨q, h⟩).mpr
        (f.quantity_naturalMap_square ⟨q, h⟩)
    | relation v => exact False.elim (IsEmpty.false v)
    | partialOp v => exact False.elim (IsEmpty.false v)

/-- Recover all test squares from the fields of the total and quantity fragment. -/
def writeHom (m : decompose A ⟶ decompose B) : A ⟶ B :=
  SheafPolynomialHom.ofPrimitiveSquares (A := A) (B := B)
    (fun s => (m.app s.val s.property).hom)
    (fun t => (total_iff (A := A) (B := B) m.app t).mp (m.pres (.total t.val) t.property))
    (fun q => (quantity_iff (A := A) (B := B) m.app q).mp (m.pres (.quantity q.val) q.property))

/-- The polynomial comparison of Theorem 10.3 recovers the entire Hom at fixed
rank and degree bounds because the retained sort components determine both arrows. -/
def homEquiv (A B : Whole r b S U) : (A ⟶ B) ≃ (decompose A ⟶ decompose B) where
  toFun := readHom
  invFun := writeHom
  left_inv _ := SheafPolynomialHom.ext rfl
  right_inv _ := DeclFields.hom_ext fun _ _ => rfl

end SHIGURE.PolyBridge
