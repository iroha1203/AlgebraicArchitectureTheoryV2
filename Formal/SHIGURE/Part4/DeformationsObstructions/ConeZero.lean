import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum

/-! # The augmented Čech contraction of a single cell in degrees −1 and 0

In Chapter 12 the indices containing a cell form a simplex. Evaluation at
its least vertex supplies the last step of the contraction to the cell value.
-/

noncomputable section
namespace SHIGURE.Cech.Cone
universe u w
variable {I : Type u} [LinearOrder I] {i : I}
variable {S : Set I} {G : Type w}

/-- Evaluate a zero-cochain at a cover member containing the cell. -/
def base (hi : i ∈ S) (x : Row S G 0) : G := x (point i) (fun _ => hi)

/-- The augmentation assigns the same cell value to each supporting vertex. -/
def constant (S : Set I) (a : G) : Row S G 0 := fun _ _ => a

/-- Any supporting vertex splits the augmentation in degree −1. -/
theorem base_constant (hi : i ∈ S) (a : G) : base hi (constant S a) = a := rfl

variable [AddCommGroup G]

/-- The oriented edge from the least vertex recovers the difference from
the base value. At the least vertex itself the correction vanishes. -/
theorem contract_zero (hi : IsLeast S i) (x : Row S G 0) :
    ∀ s hs, constant S (base hi.1 x) s hs + lower hi.1 (d x) s hs = x s hs := by
  intro s hs
  have hp : Supported S (point i) := fun _ => hi.1
  change x (point i) hp + lower hi.1 (d x) s hs = x s hs
  rcases cases_first hi hs with h | h
  · have he := hs.extend hi.1 h
    have e : face (prepend s h) 1 = point i := by
      ext k
      rw [show k = 0 by omega]
      rfl
    rw [lower_of_lt hi.1 (d x) s hs h, d_zero, row_eq x (he.face 0) hs (drop s h),
      row_eq x (he.face 1) hp e, add_comm, sub_add_cancel]
  · rw [lower_of_eq hi.1 (d x) s hs h, add_zero]
    apply row_eq
    ext k
    rw [show k = 0 by omega]
    exact h

end SHIGURE.Cech.Cone
