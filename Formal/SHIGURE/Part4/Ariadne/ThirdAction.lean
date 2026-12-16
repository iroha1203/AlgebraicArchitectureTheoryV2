import Formal.SHIGURE.Part4.Ariadne.ThirdShift

/-! # Identifying the projection kernel and its action on the three points -/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory

/-- The entire additive kernel at either vertex is the additive group of the field. -/
def kernel (v : Vertex) : selection.A v ≃+ ZMod 3 where
  toFun a := Multiplicative.toAdd (selection.act a : Translations)
  invFun a := coordinate v (Multiplicative.ofAdd a)
  left_inv _ := selection.act_injective rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Realize every arrow as a function on the three field elements. -/
def action (g : Translations) (a : ZMod 3) := a + g.toAdd

/-- The reference acts pointwise by the identity. -/
theorem reference_action (a : ZMod 3) :
    action (selection.base edge) a = a := by
  rw [base_eq_id]
  exact add_zero _

/-- Composition of the one-object category acts by composition of functions. -/
theorem action_comp (f g : SingleObj.star Translations ⟶ SingleObj.star Translations)
    (a : ZMod 3) : action (f ≫ g) a = action g (action f a) := by
  let x : Translations := f
  let y : Translations := g
  change a + (y.toAdd + x.toAdd) = a + x.toAdd + y.toAdd
  rw [add_comm y.toAdd, add_assoc]

/-- The parameter of an arrow can be read off at zero. -/
theorem action_injective : Function.Injective action := by
  intro f g h
  have e := congrFun h 0
  simp only [action, zero_add] at e
  exact e

/-- In the displayed coordinates the edge acts by the shift of Proposition 11.5a. -/
theorem displayed_action (a : ZMod 3) :
    action (record.shownDiagram.data.op edge) a = a + 1 := by
  rw [displayed]
  rfl

/-- A direct witness that retaining the original condition changes the problem. -/
theorem distinct_at_zero :
    action (record.shownDiagram.data.op edge) 0 ≠ action (selection.base edge) 0 := by
  rw [displayed_action, reference_action, zero_add]
  exact one_ne_zero

end SHIGURE.Ariadne.ThreeExample
