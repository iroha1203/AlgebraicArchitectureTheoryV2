import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyEdge

/-! # Lifting the last nonzero column of a total cycle (C.1) -/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}
  (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)

/-- The vertical cycle equation for the final possible nonzero column.
The horizontal contribution from its right is zero. -/
theorem vertical_cycle {i j n : ℕ} (x : K.diagonal n) (e : i + (j+1) = n)
    (hc : ∀ m (h : n = m + 1), K.differential m (h ▸ x) = 0)
    (hr : ∀ b, x.val (i+1) b = 0) : K.v i j (x.val i (j+1)) = 0 := by
  subst n
  have eq := congrArg (fun z : K.diagonal (i+j) => z.val i j) (hc (i+j) rfl)
  change (K.differential (i+j) x).val i j = 0 at eq
  rw [differential_apply, hr, map_zero, zero_add] at eq
  exact (isUnit_one.neg.pow i).smul_eq_zero.mp eq

/-- Exactness at the augmented bottom and exactness in positive degrees
supply a vertical preimage in either case. -/
theorem last_lift
    (hb : ∀ i, Function.Exact (K.v i 0) (a i))
    (hp : ∀ i j, Function.Exact (K.v i (j+1)) (K.v i j))
    {i j n : ℕ} (x : K.diagonal n) (e : i+j = n) (ha : edge a n x = 0)
    (hc : ∀ m (h : n = m + 1), K.differential m (h ▸ x) = 0)
    (hr : ∀ b, x.val (i+1) b = 0) :
    ∃ y, K.v i j y = x.val i j := by
  cases j with
  | zero =>
    subst n
    exact (hb i _).mp ha
  | succ j => exact (hp i j _).mp (vertical_cycle x e hc hr)

end SHIGURE.Transitivity.Grid
