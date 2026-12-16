import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure

/-! # Preservation and reflection along the input identifications -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

variable {X X' Y Y' Z W : ZariskiSheaf B} (i : X ≅ X') (j : Y ≅ Y')
  (m : X ⟶ Y) (n : X' ⟶ Y') (h : i.hom ≫ n = m ≫ j.hom)

include h

/-- Passing to the inverse tuple identifications preserves the square. -/
theorem inverse_square : i.inv ≫ m = n ≫ j.inv := by
  rw [← cancel_epi i.hom, i.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    j.hom_inv_id, Category.comp_id]

/-- A total operation or quantity commutes on one tuple exactly when it commutes
on the other. The output is unchanged by the selection of input positions. -/
theorem arrow_iff (p : X ⟶ Z) (q : Y ⟶ W) (o : Z ⟶ W) :
    p ≫ o = m ≫ q ↔ (i.inv ≫ p) ≫ o = n ≫ j.inv ≫ q := by
  rw [← cancel_epi i.hom, Category.assoc, i.hom_inv_id_assoc, ← Category.assoc i.hom n,
    h, Category.assoc m, j.hom_inv_id_assoc]

/-- Subsheaf inclusion can be tested on either of the identified tuple sheaves. -/
theorem predicate_iff (p : SheafPredicate X) (q : SheafPredicate Y) :
    p.carrier ≤ (q.preimage m).carrier ↔
      (p.preimage i.inv).carrier ≤ ((q.preimage j.inv).preimage n).carrier := by
  constructor
  · intro k
    change (p.preimage i.inv).carrier ≤ (q.preimage (n ≫ j.inv)).carrier
    rw [← inverse_square i j m n h]
    exact SheafPredicate.respects_comp (P := p.preimage i.inv) (Q := p)
      (f := i.inv) le_rfl k
  · intro k
    have r := SheafPredicate.respects_comp (le_preimage_inv_hom i p) k
    change p.carrier ≤ (q.preimage ((i.hom ≫ n) ≫ j.inv)).carrier at r
    rwa [h, Category.assoc, j.hom_inv_id, Category.comp_id] at r

end SHIGURE.SheafBridge
