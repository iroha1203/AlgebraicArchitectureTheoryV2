import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-! # Restricting additive coordinates in Theorem 11.12

## Implementation notes

The first two degrees of the relative complex have an unrestricted
extra summand. Keeping a product with the full extra group identifies
the projections to the old data without a choice of representatives.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
universe u v w
variable {G : Type u} {H : Type v} {A : Type w}
  [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]

/-- Restrict a change of coordinates that detects membership by
its first component alone. -/
def restrictPair (E : G ≃+ H × A) (P : AddSubgroup G) (Q : AddSubgroup H)
    (h : ∀ x, x ∈ P ↔ (E x).1 ∈ Q) : P ≃+ Q × A where
  toFun x := (⟨(E x.val).1, (h _).mp x.property⟩, (E x.val).2)
  invFun y := ⟨E.symm (y.1.val, y.2), (h _).mpr (by rw [E.apply_symm_apply]; exact y.1.property)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x.val)
  right_inv y := Prod.ext
    (Subtype.ext (congrArg Prod.fst (E.apply_symm_apply (y.1.val, y.2))))
    (congrArg (fun p : H × A => p.2) (E.apply_symm_apply (y.1.val, y.2)))
  map_add' x y := Prod.ext
    (Subtype.ext (congrArg Prod.fst (map_add E x.val y.val)))
    (congrArg (fun p : H × A => p.2) (map_add E x.val y.val))

/-- The higher degrees only change the indexing of the same values. -/
def restrictGroup (E : G ≃+ H) (P : AddSubgroup G) (Q : AddSubgroup H)
    (h : ∀ x, x ∈ P ↔ E x ∈ Q) : P ≃+ Q where
  toFun x := ⟨E x.val, (h _).mp x.property⟩
  invFun y := ⟨E.symm y.val, (h _).mpr (by rw [E.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x.val)
  right_inv y := Subtype.ext (E.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add E x.val y.val)

end SHIGURE.Ariadne.Subdivision
