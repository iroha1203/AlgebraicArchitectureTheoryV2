import Formal.SHIGURE.Part4.Ariadne.VisibleRows
import Formal.SHIGURE.Part4.Ariadne.FiberData

/-! # Compressing the equation in the cokernel in Step 2 of Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Visible
open Blocks Fiber Module
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
variable (S : System k X Z V B)

/-- The public operator after removing the image of the private differential. -/
def operator : Z →ₗ[k] V ⧸ LinearMap.range S.D :=
  (LinearMap.range S.D).mkQ.comp S.F

/-- An empty public relation is represented by one inconsistent equation. -/
theorem inconsistent (h : relation S = ∅) (z : Z) :
    z ∈ relation S ↔ (0 : k) = 1 := by
  rw [h]
  exact iff_of_false (Set.notMem_empty _) zero_ne_one

variable [FiniteDimensional k Z]

/-- For every public solution the same independent rows describe the
entire relation, including the case of no equations. -/
theorem compress (x : relation S) :
    count (operator S) ≤ finrank k Z ∧ LinearIndependent k (row (operator S)) ∧
      ∀ z : Z, z ∈ relation S ↔ ∀ i, row (operator S) i z = row (operator S) i x.val := by
  refine ⟨count_le _, independent _, fun z => ?_⟩
  rw [← rows_iff]
  have hx : operator S x.val = (LinearMap.range S.D).mkQ S.r := x.property
  rw [hx]
  rfl

/-- A complete affine presentation with an explicit alternative for inconsistency. -/
theorem presentation :
    (∃ (n : ℕ) (a : Fin n → Dual k Z) (b : Fin n → k),
      n ≤ finrank k Z ∧ LinearIndependent k a ∧
        ∀ z : Z, z ∈ relation S ↔ ∀ i, a i z = b i) ∨
    (∀ z : Z, z ∈ relation S ↔ (0 : k) = 1) := by
  rcases (relation S).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact .inr (inconsistent S he)
  · exact .inl ⟨_, _, fun i => row (operator S) i x, compress S ⟨x, hx⟩⟩

end SHIGURE.Ariadne.Visible
