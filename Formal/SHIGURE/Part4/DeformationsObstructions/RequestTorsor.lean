import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTaylor

/-! # The torsor of internal coefficients in Proposition 12.20

## Implementation notes

We use `solves_iff` to check closure directly on the solutions over the dual
numbers. Identifying the solution set with the kernel via a chosen lift
would introduce an origin. Here both operations compute on the internal
coefficients and the prescribed variation stays fixed.
-/

noncomputable section
namespace SHIGURE.Request

variable {k Z T J : Type*} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
  [Fintype T] [Fintype Z] (h : Solves F t z) (hne : Nonempty (Solutions F t z τ))

/-- Proposition 12.20. At a solution of the original system, the kernel
of the internal Jacobian acts simply transitively whenever a lift exists. -/
def torsor : AddTorsor (LinearMap.ker (internal F t z)) (Solutions F t z τ) where
  nonempty := hne
  vadd a x := by
    refine ⟨a.val + x.val, (solves_iff F t z τ h _).mpr ?_⟩
    rw [map_add, LinearMap.mem_ker.mp a.property, zero_add]
    exact (solves_iff F t z τ h _).mp x.property
  zero_vadd x := Subtype.ext (zero_add x.val)
  add_vadd a b x := Subtype.ext (add_assoc a.val b.val x.val)
  vsub x y := by
    refine ⟨x.val - y.val, LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub, sub_eq_zero]
    have hx := (solves_iff F t z τ h _).mp x.property
    have hy := (solves_iff F t z τ h _).mp y.property
    exact add_left_cancel (hx.trans hy.symm)
  vsub_vadd' x y := Subtype.ext (sub_add_cancel x.val y.val)
  vadd_vsub' a x := Subtype.ext (add_sub_cancel_right a.val x.val)

/-- In the torsor of Proposition 12.20, translation adds the kernel vector
to each internal coefficient of the given lift. -/
theorem torsor_vadd_apply (a : LinearMap.ker (internal F t z)) (x : Solutions F t z τ) (j : Z) :
    ((torsor F t z τ h hne).vadd a x).val j = a.val j + x.val j := rfl

/-- In the torsor of Proposition 12.20, the vector carrying the second lift
to the first has coefficients given by target minus source. -/
theorem torsor_vsub_apply (x y : Solutions F t z τ) (j : Z) :
    ((torsor F t z τ h hne).vsub x y).val j = x.val j - y.val j := rfl

end SHIGURE.Request
