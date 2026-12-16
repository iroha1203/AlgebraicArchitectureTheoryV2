import Formal.SHIGURE.Part4.Ariadne.ThirdModel

/-! # The constant tower and its original repair in the three-element example -/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory
variable {x y : Vertex}

/-- The unmodified operation is the identity translation. -/
theorem base_eq_id (e : Edge Vertex) :
    selection.base e = 𝟙 (SingleObj.star Translations) :=
  Category.id_comp (𝟙 (SingleObj.star Translations))

/-- All paths act by the identity. -/
theorem path_eq_id (a : Quiver.Path x y) :
    selection.path a = 𝟙 (SingleObj.star Translations) := by
  induction a with
  | nil => rfl
  | @cons y z a l ih =>
    change selection.path a ≫ selection.base ⟨y, z, l⟩ = _
    rw [ih, base_eq_id, Category.id_comp]

/-- Transport on the translation kernel is the identity. -/
theorem rho_eq_self (a : Quiver.Path x y) (b : selection.A x) :
    selection.rho a b = b := by
  symm
  apply selection.rho_unique a b
  rw [path_eq_id, Category.id_comp, Category.comp_id]
  rfl

/-- There are no comparison choices to make in this finite example. -/
def frame : Frame cells selection where
  bijective e := by
    have h : ⇑(selection.edgeRho e) = id := funext (rho_eq_self e.2.2.toPath)
    rw [h]
    exact Function.bijective_id
  compare f := (show Empty from f).elim
  aligns f := (show Empty from f).elim
  central f := (show Empty from f).elim

/-- There are no three-cells to compare. -/
theorem coherent : frame.Coherent := fun g => (show Empty from g).elim

/-- The reference diagram satisfies all the fixed face relations. -/
theorem fixed : layout.P.Fixed frame := fun f => (show Empty from f).elim

/-- The original identity operation with the sole candidate forbidden. -/
def repair : Repair frame layout ∅ where
  lift := selection.lift
  op := selection.base
  over := selection.over
  factor _ := rfl
  face f := (show Empty from f).elim
  fixed _ _ := rfl
  forbidden _ _ := rfl

end SHIGURE.Ariadne.ThreeExample
