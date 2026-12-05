import Mathlib.LinearAlgebra.TensorPower.Symmetric

/-! # Linear descent through the actual symmetric tensor power

A symmetric multilinear map factors through mathlib's permutation quotient.
The construction retains the actual tensor power, including an empty index.
-/

universe u v w z

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommSemiring R] {ι : Type u}
  {M : Type v} [AddCommMonoid M] [Module R M]
  {N : Type w} [AddCommMonoid N] [Module R N]

/-- Descend a symmetric multilinear map through the permutation quotient. -/
def symPowerLift (f : MultilinearMap R (fun _ : ι => M) N)
    (hf : ∀ (e : Equiv.Perm ι) (x : ι → M), f (x ∘ e) = f x) :
    SymmetricPower R ι M →ₗ[R] N := by
  let L := PiTensorProduct.lift f
  have hL : addConGen (SymmetricPower.Rel R ι M) ≤ AddCon.ker L.toAddMonoidHom := by
    apply AddCon.addConGen_le
    intro x y h
    cases h with
    | perm e x =>
      change L (PiTensorProduct.tprod R x) = L (PiTensorProduct.tprod R (x ∘ e))
      simpa only [L, PiTensorProduct.lift.tprod] using (hf e x).symm
  let q := AddCon.lift _ L.toAddMonoidHom hL
  exact
    { q with
      map_smul' := fun r x => AddCon.induction_on x fun t => by
        change L (r • t) = r • L t
        exact L.map_smul r t }

/-- The descended map retains every original pure tensor value. -/
@[simp] theorem symPowerLift_tprod (f : MultilinearMap R (fun _ : ι => M) N)
    (hf : ∀ (e : Equiv.Perm ι) (x : ι → M), f (x ∘ e) = f x)
    (x : ι → M) :
    symPowerLift f hf (SymmetricPower.tprod R x) = f x :=
  PiTensorProduct.lift.tprod (φ := f) x

/-- Pure symmetric tensors determine every linear map from the quotient. -/
@[ext] theorem symPowerLinearMap_ext
    {f g : SymmetricPower R ι M →ₗ[R] N}
    (h : ∀ x : ι → M, f (SymmetricPower.tprod R x) = g (SymmetricPower.tprod R x)) :
    f = g := by
  apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R ι M)
  rintro _ ⟨x, rfl⟩
  exact h x

end SHIGURE.PolynomialRealizations
