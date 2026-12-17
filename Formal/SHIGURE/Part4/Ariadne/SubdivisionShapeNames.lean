import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeGraph

/-! # Enumerating the edges after subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- Name the two new edges separately from all surviving old edges. -/
def names : Edge (Node e) ≃ Rest e ⊕ Bool where
  toFun := by
    rintro ⟨x, y, a⟩
    change Link e x y at a
    cases a with
    | keep b => exact .inl b
    | first => exact .inr false
    | second => exact .inr true
  invFun
    | .inl b => keep e b
    | .inr false => first e
    | .inr true => second e
  left_inv := by
    rintro ⟨x, y, a⟩
    change Link e x y at a
    cases a <;> rfl
  right_inv := by
    rintro (b | (_ | _)) <;> rfl

/-- Unchanged edges remain distinguishable, including parallel edges. -/
theorem keep_injective : Function.Injective (keep e) :=
  fun _ _ h => Sum.inl.inj (congrArg (names e) h)

/-- Every edge is either one of the two segments or a surviving name. -/
theorem cases_edge (a : Edge (Node e)) :
    (∃ b, a = keep e b) ∨ a = first e ∨ a = second e := by
  obtain ⟨b, rfl⟩ := (names e).symm.surjective a
  rcases b with b | (_ | _)
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The first segment cannot be confused with any surviving edge. -/
theorem keep_ne_first (b : Rest e) : keep e b ≠ first e := by
  intro h
  cases (show (Sum.inl b : Rest e ⊕ Bool) = .inr false from
    congrArg (names e) h)

/-- The second segment cannot be confused with any surviving edge. -/
theorem keep_ne_second (b : Rest e) : keep e b ≠ second e := by
  intro h
  cases (show (Sum.inl b : Rest e ⊕ Bool) = .inr true from
    congrArg (names e) h)

/-- Even for a loop the two inserted segments are distinct. -/
theorem first_ne_second : first e ≠ second e := by
  intro h
  exact Bool.false_ne_true (Sum.inr.inj (show (Sum.inr false : Rest e ⊕ Bool) = .inr true
    from congrArg (names e) h))

end SHIGURE.Ariadne.Subdivision
