import Formal.SHIGURE.Part4.DeformationsObstructions.TotalMap

/-! # Exactness of each augmented horizontal row -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- Exactness at the three possible kinds of positions in the row. -/
structure Exact : Prop where
  /-- A global cochain is determined by its restrictions. -/
  injective : ∀ q, Function.Injective (E.restrict q)
  /-- Strict agreement comes from a global cochain. -/
  glue : ∀ q (a : B.X 0 q), B.h 0 q a = 0 → ∃ x, E.restrict q x = a
  /-- Every positive cover cocycle has a primitive. -/
  positive : ∀ n q (a : B.X (n+1) q), B.h (n+1) q a = 0 → ∃ b, B.h n q b = a

/-- If the total differential is a global image, its first component vanishes. -/
theorem first_closed (n q j : ℕ) (e : q+(n+1) = j) (z : B.diag n q) (y : K.X j)
    (h : B.diff n q z = E.insert (n+1) q j e y) : B.h n q (B.first n q z) = 0 := by
  rw [← B.first_diff,h,E.insert_succ,B.first_rest]

/-- At the last term the horizontal equation gives descent, and the vertical
equation forces the prescribed global differential. -/
theorem last (H : E.Exact) (q : ℕ) (z : B.diag 0 q) (y : K.X (q+1))
    (h : B.diff 0 q z = E.insert 1 q (q+1) rfl y) :
    ∃ x : K.X q, K.d q (q+1) x = y ∧ z = E.restrict q x := by
  obtain ⟨x,hx⟩ := H.glue q _ (E.first_closed 0 q (q+1) rfl z y h)
  change E.restrict q x = z at hx
  refine ⟨x,H.injective _ ?_,hx.symm⟩
  rw [← hx,B.diff_zero,E.closed,E.natural] at h
  exact congrArg (fun p : B.X 1 q × B.X 0 (q+1) => p.2) h

end Augmentation

end SHIGURE.Totalization
