import Formal.SHIGURE.Part6.OverwritePareto.Plans.Solver
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Failure

/-! # Transporting rejected schedules to actual assignments

## Implementation notes

For a failed schedule all face slopes already match. Otherwise every
input would have the common answer of impossibility. We can therefore
read a putative common physical assignment in the same column order as
the equations. This also transports the impossibility answer.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix Correction.Effective
universe u w t r s
variable {R : Type u} [CommRing R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V}
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  {S B : Type*} [LinearOrder B] (K : S → Finset (Edge V))
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  {J : Type*} {A : J → Type*}

local notation "c" => (fun s => scalarOrder key (K s) d)
local notation "leftMat" => (fun s => D.matrixD (K s) (c s) rows)
local notation "inputMat" => (fun s => D.matrixB (K s) (Equiv.refl _) rows)
local notation "baseVec" => (fun s => D.matrixBase (K s) rows)

variable [DecidableEq (Edge V)]

/-- The same pair rules out every common physical result, even if
a result purports to report an insoluble input. -/
theorem no_common_written (s : S)
    (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    {x y : Fin n → R}
    (no : ¬ ∃ z, (equation (leftMat s) (inputMat s) (baseVec s)).Valid x z ∧
      (equation (leftMat s) (inputMat s) (baseVec s)).Valid y z) :
    ¬ ∃ z, D.Writes (K s) x z ∧ D.Writes (K s) y z := by
  rintro ⟨z, hx, hy⟩
  obtain ⟨a, rfl⟩ := (writeOrder (K s) (c s) R).surjective z
  exact no ⟨a, (D.ordered_writes (K s) (c s) rows align x a).mpr hx,
    (D.ordered_writes (K s) (c s) rows align y a).mpr hy⟩

variable [IsDomain R] [DecidableEq R] {l k : ℕ} (L : Smith.System R l n k)
  (σ : Smith.Strategy R) (O : Rows R J n) [LinearOrder J]

/-- Evaluate one reported test, using only its scope and questions
with the original input data and the arithmetic strategy. -/
def failedWrites (s : S) (js : List J) : Option ((Fin n → R) × (Fin n → R)) :=
  failureData L (leftMat s) (inputMat s) (baseVec s) σ O js

/-- Theorem 21.34. Both returned inputs meet the original constraints,
agree on the observations and refute a common assignment. -/
theorem failedWrites_some (s : S) (js : List J)
    (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f)) {x y}
    (h : D.failedWrites K key rows L σ O s js = some (x, y)) :
    x ∈ domain L ∧ y ∈ domain L ∧ O.Matches js.toFinset (O.A *ᵥ x) y ∧
      ¬ ∃ z, D.Writes (K s) x z ∧ D.Writes (K s) y z := by
  unfold failedWrites at h
  obtain ⟨hx, hy, same, _, no⟩ := failureData_some _ _ _ _ _ _ _ h
  exact ⟨hx, hy, same, D.no_common_written K key rows s align no⟩

end SHIGURE.Ariadne.Network.Primitives
