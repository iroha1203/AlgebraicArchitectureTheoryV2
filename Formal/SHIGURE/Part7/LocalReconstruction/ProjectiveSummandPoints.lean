import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafExamples
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSpectrumTests

/-! # Points of the two-component example in Theorem 22.2a(3)

## Implementation notes

The first summand over a product ring is finite projective. It has
no global frame over a nontrivial base. After any change of coefficients its tensors
vanish precisely when the image of the first idempotent vanishes.
The spectrum comparison transports this test to actual pulled-back
sections. Projecting to the two factors gives opposite answers.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.Summand

open AlgebraicGeometry CategoryTheory CoefficientDescent ModuleSheaf PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra (R × R) S]

/-- The first idempotent acts as the identity on every element of the summand. -/
theorem fixed (m : firstFactor R) : ((1, 0) : R × R) • m = m := @one_mul R _ m

/-- The actual inclusion of the summand sends the unit of the first factor
to the first idempotent. -/
def inclusion : firstFactor R →ₗ[R × R] R × R where
  toFun x := (x, 0)
  map_add' _ _ := Prod.ext rfl (zero_add (0 : R)).symm
  map_smul' a _ := Prod.ext rfl (mul_zero a.2).symm

/-- The zero module test is exact, with no flatness or nontriviality condition. -/
theorem tensor_subsingleton_iff :
    Subsingleton (S ⊗[R × R] firstFactor R) ↔ algebraMap (R × R) S (1, 0) = 0 := by
  constructor
  · intro h
    let m : firstFactor R := (1 : R)
    let L := (TensorProduct.rid (R × R) S).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : S →ₗ[R × R] S) (inclusion R))
    have e := congrArg L (h.elim ((1 : S) ⊗ₜ[R × R] m) 0)
    rw [map_zero] at e
    change (TensorProduct.rid (R × R) S) ((1 : S) ⊗ₜ[R × R] ((1, 0) : R × R)) = 0 at e
    rwa [TensorProduct.rid_tmul, Algebra.smul_def, mul_one] at e
  · intro h
    have all_zero (x : S ⊗[R × R] firstFactor R) : x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul s m =>
          rw [← fixed R m, ← TensorProduct.smul_tmul, Algebra.smul_def, h, zero_mul,
            TensorProduct.zero_tmul]
      | add _ _ hx hy => rw [hx, hy, zero_add]
    exact ⟨fun x y => (all_zero x).trans (all_zero y).symm⟩

/-- The pulled-back sheaf has exactly one point on the test spectrum
precisely when the test kills the first component. -/
theorem points_subsingleton_iff :
    Subsingleton (ModulePoint (sheaf (firstFactor R)) (affine (R × R) S)) ↔
      algebraMap (R × R) S (1, 0) = 0 := by
  obtain ⟨hf, hp⟩ := finiteLocallyFree_iff_finite_projective.mp (firstFactor_finite R)
  exact (spectrumPoints (firstFactor R) S).subsingleton_congr.symm.trans
    (tensor_subsingleton_iff R S)

/-- Over a nontrivial ring this nonfree carrier separates the two projections
already on their sheaf points. -/
theorem projection_test [Nontrivial R] :
    ¬ Module.Free (R × R) (firstFactor R) ∧
      (letI := (RingHom.fst R R).toAlgebra
       ¬ Subsingleton (ModulePoint (sheaf (firstFactor R)) (affine (R × R) R))) ∧
      (letI := (RingHom.snd R R).toAlgebra
       Subsingleton (ModulePoint (sheaf (firstFactor R)) (affine (R × R) R))) := by
  refine ⟨firstFactor_notFree R, ?_, ?_⟩
  · letI := (RingHom.fst R R).toAlgebra
    exact fun h => one_ne_zero ((points_subsingleton_iff R R).mp h : (1 : R) = 0)
  · letI := (RingHom.snd R R).toAlgebra
    exact (points_subsingleton_iff R R).mpr rfl

end

end SHIGURE.Reconstruction.ProjectiveTests.Summand
