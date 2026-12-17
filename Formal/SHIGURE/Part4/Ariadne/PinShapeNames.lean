import Formal.SHIGURE.Part4.Ariadne.PinShapeGraph

/-! # Classifying every edge in Proposition 11.10 -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- Distinct original names and exactly the added copies. -/
def names : Edge (Node D) ≃ Edge V ⊕ Free D where
  toFun
    | ⟨⟨x⟩, ⟨y⟩, Sum.inl a⟩ => Sum.inl ⟨x, y, a⟩
    | ⟨⟨x⟩, ⟨y⟩, Sum.inr a⟩ => Sum.inr ⟨⟨x, y, a.val⟩, a.property⟩
  invFun := Sum.elim (old D) (copy D)
  left_inv := by
    rintro ⟨⟨x⟩, ⟨y⟩, a⟩
    cases a <;> rfl
  right_inv := by
    rintro (a | b) <;> rfl

/-- Read an original name. -/
theorem names_old (e : Edge V) : names D (old D e) = Sum.inl e := rfl

/-- Read the source of a new name, together with its eligibility. -/
theorem names_copy (e : Free D) : names D (copy D e) = Sum.inr e := rfl

/-- Parallel copies never identify two old names. -/
theorem old_injective : Function.Injective (old D) :=
  fun _ _ h => Sum.inl.inj (congrArg (names D) h)

/-- Every fresh edge is distinct from each old name. -/
theorem old_ne_copy (a : Edge V) (e : Free D) : old D a ≠ copy D e := by
  intro h
  have g := congrArg (names D) h
  rw [names_old, names_copy] at g
  cases g

end SHIGURE.Ariadne.Pin
