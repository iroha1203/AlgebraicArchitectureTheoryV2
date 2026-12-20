import Formal.SHIGURE.Part6.RepairObservation.Charts.Matrices

/-! # Components of the block equations (21.10)

## Implementation notes

The two projections from a vector indexed by a sum recover its original
coordinates. These calculations take place over any commutative ring, so the
same equations describe both a solution over a chart and its residual tests.
-/

namespace SHIGURE.RepairCharts

open Matrix

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R]

/-- A stacked equation holds precisely when the equations on both sets
of rows hold with the prescribed components of the right hand side. -/
theorem stack_eq [Fintype N] (L : Matrix I N R) (O : Matrix J N R)
    (v : N → R) (s : I → R) (y : J → R) :
    fromRows L O *ᵥ v = Sum.elim s y ↔ L *ᵥ v = s ∧ O *ᵥ v = y := by
  rw [fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (Sum.inl i)), funext (fun j => congrFun h (Sum.inr j))⟩
  · rintro ⟨h, k⟩
    rw [h, k]

/-- In particular a vector belongs to the kernel of the stacked map
precisely when it belongs to both kernels. -/
theorem stack_zero [Fintype N] (L : Matrix I N R) (O : Matrix J N R) (v : N → R) :
    fromRows L O *ᵥ v = 0 ↔ L *ᵥ v = 0 ∧ O *ᵥ v = 0 := by
  have h : (Sum.elim (0 : I → R) (0 : J → R)) = 0 := by
    funext i
    cases i <;> rfl
  rw [← h, stack_eq]

namespace Equations

variable (E : Equations R I N P H J) [Fintype N]

/-- The representative of an observed value in Proposition 21.13 obeys
exactly the known equations and the specified observations. -/
theorem Q_eq (v : N → R) (y : J → R) :
    E.Q *ᵥ v = Sum.elim E.s y ↔ E.L *ᵥ v = E.s ∧ E.O *ᵥ v = y :=
  stack_eq _ _ _ _ _

/-- The joint kernel in Theorem 21.12 contains the invisible input differences. -/
theorem Q_zero (v : N → R) :
    E.Q *ᵥ v = 0 ↔ E.L *ᵥ v = 0 ∧ E.O *ᵥ v = 0 :=
  stack_zero _ _ _

variable [Fintype H]

/-- The two components of the simultaneous equation read off the known
equations and the repair equation (21.9), with its prescribed sign. -/
theorem M_eq (x : N ⊕ H → R) :
    E.M *ᵥ x = E.c ↔ E.L *ᵥ (x ∘ Sum.inl) = E.s ∧
      E.D *ᵥ (x ∘ Sum.inr) = E.b + E.B *ᵥ (x ∘ Sum.inl) := by
  rw [M, fromBlocks_mulVec, zero_mulVec, add_zero, neg_mulVec, c]
  have hs : -(E.B *ᵥ (x ∘ Sum.inl)) + E.D *ᵥ (x ∘ Sum.inr) = E.b ↔
      E.D *ᵥ (x ∘ Sum.inr) = E.b + E.B *ᵥ (x ∘ Sum.inl) := by
    rw [add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  rw [← hs]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (Sum.inl i)), funext (fun j => congrFun h (Sum.inr j))⟩
  · rintro ⟨h, k⟩
    rw [h, k]

/-- Assembly and extraction of a simultaneous input and correction, before
testing consistency by the rank of the augmented matrix. -/
theorem simultaneous_iff :
    (∃ v h, E.L *ᵥ v = E.s ∧ E.D *ᵥ h = E.b + E.B *ᵥ v) ↔ ∃ x, E.M *ᵥ x = E.c := by
  constructor
  · rintro ⟨v, h, hv, hh⟩
    exact ⟨Sum.elim v h, (E.M_eq _).mpr ⟨hv, hh⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, (E.M_eq x).mp hx⟩

/-- Equation (21.10), the first component contains the differential and
input terms, while the second is exactly the joint observation. -/
theorem K_mulVec (x : H ⊕ N → R) :
    E.K *ᵥ x = Sum.elim (E.D *ᵥ (x ∘ Sum.inl) + E.B *ᵥ (x ∘ Sum.inr))
      (E.Q *ᵥ (x ∘ Sum.inr)) := by
  rw [K, fromBlocks_mulVec, zero_mulVec, zero_add]

end Equations

end SHIGURE.RepairCharts
