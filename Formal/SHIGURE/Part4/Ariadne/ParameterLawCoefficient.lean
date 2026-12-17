import Formal.SHIGURE.Part4.Ariadne.ParameterLawEdge
import Mathlib.Algebra.Module.Submodule.Ker

/-! # Testing and parametrizing affine equations in Theorem 11.11

## Implementation notes

The codomain can be a product of comparison spaces, so one equation
can express all the laws at once. The coefficient test allows any
affine substitution, including a redundant list of parameters.
Only the optional kernel coordinates use a chosen solution. Keeping
the zero fiber as a subtype lets the test apply even to inconsistent
systems, for which there is no choice of origin.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
universe u v i j r
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {Q : Type j} [AddCommGroup Q] [Module k Q] {ι : Type r}
  (f : P →ᵃ[k] A)

/-- Theorem 11.11. The constant term and columns after substitution
decide whether the law holds on the entire image of `v`. The basis
belongs to the space of free parameters. -/
theorem vanishes_iff_coefficients (v : Q →ᵃ[k] P) (b : Module.Basis ι k Q) :
    (∀ q, f (v q) = 0) ↔
      f (v 0) = 0 ∧ ∀ a, f.linear (v.linear (b a)) = 0 := by
  constructor
  · intro h
    refine ⟨h 0, fun a => ?_⟩
    have e : f.comp v = 0 := AffineMap.ext h
    exact congrArg (fun g : Q →ᵃ[k] A => g.linear (b a)) e
  · rintro ⟨h₀, h⟩ q
    have e : f.comp v = 0 := by
      apply AffineMap.ext_linear (p := 0)
      · exact h₀
      · apply b.ext
        exact h
    exact AffineMap.congr_fun e q

variable (p : P)

/-- Theorem 11.11. Any solution can serve as the origin. Translation
by that point gives independent linear parameters for every solution. -/
def zeroFiberEquiv (hp : f p = 0) : LinearMap.ker f.linear ≃ {x : P // f x = 0} where
  toFun z := ⟨z.val + p, by
    have e : f (z.val + p) = f.linear z.val + f p := f.map_vadd p z.val
    rw [e, LinearMap.map_coe_ker, hp, zero_add]⟩
  invFun x := ⟨x.val - p, by
    have e : f.linear (x.val - p) = f x.val - f p := f.linearMap_vsub x.val p
    rw [LinearMap.mem_ker, e, x.property, hp, sub_self]⟩
  left_inv z := Subtype.ext (add_sub_cancel_right z.val p)
  right_inv x := Subtype.ext (sub_add_cancel x.val p)

variable (hp : f p = 0)

/-- Read the ambient coordinates of the solution given by `zeroFiberEquiv`. -/
theorem zeroFiberEquiv_apply (z : LinearMap.ker f.linear) :
    (zeroFiberEquiv f p hp z).val = z.val + p := rfl

/-- Recover the displacement from the chosen solution in `zeroFiberEquiv`. -/
theorem zeroFiberEquiv_symm_apply (x : {x : P // f x = 0}) :
    ((zeroFiberEquiv f p hp).symm x).val = x.val - p := rfl

end SHIGURE.Ariadne.AffineFamily
