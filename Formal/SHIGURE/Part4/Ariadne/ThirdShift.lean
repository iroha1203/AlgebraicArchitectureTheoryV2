import Formal.SHIGURE.Part4.Ariadne.ThirdTower
import Formal.SHIGURE.Part4.Ariadne.MovedConstruction
import Formal.SHIGURE.Part4.Ariadne.MovedConjugation

/-! # Transport of the forbidden edge by a single translation in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory

/-- A translation is a genuine automorphism in the projection kernel. -/
def coordinate (x : Vertex) (g : Translations) : selection.A x :=
  (selection.coordinates x).symm (Additive.ofMul
    ⟨⟨g, (g⁻¹ : Translations), inv_mul_cancel g, mul_inv_cancel g⟩, Aut.ext rfl⟩)

/-- The nonzero translation of the target. -/
def tau : Translations := Multiplicative.ofAdd 1

/-- Leave the source unchanged and translate the target by one. -/
def shift : selection.C0
  | .p => coordinate .p 1
  | .q => coordinate .q tau

/-- The general fixed identification on the same physical repair. -/
def record : Moved frame layout ∅ := repair.moveRecord shift

/-- The source component acts as the identity. -/
theorem source : arrow (record.theta .p) = 𝟙 (SingleObj.star Translations) := rfl

/-- The target component is the indicated nonzero translation. -/
theorem target : arrow (record.theta .q) = tau := rfl

/-- The forbidden edge is constrained by the transported equation. -/
theorem carried :
    record.shownDiagram.data.op edge =
      (record.theta .p).val.inv ≫ selection.base edge ≫ arrow (record.theta .q) :=
  record.forbidden candidate (fun h => h)

/-- The displayed edge is now translation by one. -/
theorem displayed : record.shownDiagram.data.op edge = tau := by
  rw [carried, base_eq_id]
  change 𝟙 (SingleObj.star Translations) ≫ 𝟙 _ ≫ arrow (record.theta .q) = tau
  rw [Category.id_comp, Category.id_comp, target]

/-- The old forbidden-edge condition rejects this same transported record. -/
theorem violates_old : record.shownDiagram.data.op edge ≠ selection.base edge := by
  rw [displayed, base_eq_id]
  exact one_ne_zero (α := ZMod 3)

end SHIGURE.Ariadne.ThreeExample
