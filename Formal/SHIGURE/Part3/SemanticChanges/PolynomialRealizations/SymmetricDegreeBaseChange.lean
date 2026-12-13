import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricScalarExtension
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricProjectiveBridge
import Formal.SHIGURE.Part2.AffineBaseChange

/-! # Coherence of the canonical symmetric-degree coefficient extension

The canonical product map agrees with the existing whole-algebra
base-change equivalence on all elements, as well as on original generators.
-/

universe u v
noncomputable section
open scoped TensorProduct

namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- The tensor unit is respected by the arbitrary scalar-extension equivalence. -/
theorem symDegreeBaseChange_unit (n : ℕ) :
    (symPowerCongr (ι := ULift.{u} (Fin n)) (TensorProduct.lid R M)).toLinearMap.comp
      (symDegreeBaseChangeEquiv (R := R) (S := R) (M := M) n).toLinearMap =
      (TensorProduct.lid R (SymmetricDegree R M n)).toLinearMap := by
  apply symDegreeScalarTensor_ext
  intro r x
  change symPowerMap (TensorProduct.lid R M).toLinearMap
      (symDegreeBaseChangeEquiv (R := R) (S := R) n
        (r ⊗ₜ[R] SymmetricPower.tprod R x)) = r • SymmetricPower.tprod R x
  rw [symDegreeBaseChangeEquiv_tmul_tprod, map_smul, symPowerMap_tprod]
  simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]

/-- Original symmetric products commute with the existing whole-algebra base change. -/
theorem symDegreeBaseChange_product (n : ℕ) :
    (symPowerToAlgebra S (S ⊗[R] M) n).comp
      (symDegreeBaseChangeEquiv (R := R) (S := S) (M := M) n).toLinearMap =
    (SHIGURE.baseChangeSymmetric S M).toLinearMap.comp
      ((symPowerToAlgebra R M n).baseChange S) := by
  apply symDegreeScalarTensor_ext
  intro s x
  change symPowerToAlgebra S (S ⊗[R] M) n
      (symDegreeBaseChangeEquiv n (s ⊗ₜ[R] SymmetricPower.tprod R x)) =
    SHIGURE.baseChangeSymmetric S M
      (s ⊗ₜ[R] symPowerToAlgebra R M n (SymmetricPower.tprod R x))
  rw [symDegreeBaseChangeEquiv_tmul_tprod, map_smul,
    symPowerToAlgebra_tprod, symPowerToAlgebra_tprod]
  have hprod :
      SHIGURE.baseChangeSymmetric S M
        ((1 : S) ⊗ₜ[R] ∏ i, SymmetricAlgebra.ι R M (x i)) =
        ∏ i, SymmetricAlgebra.ι S (S ⊗[R] M) ((1 : S) ⊗ₜ[R] x i) := by
    rw [show ((1 : S) ⊗ₜ[R] ∏ i, SymmetricAlgebra.ι R M (x i)) =
      ∏ i, ((1 : S) ⊗ₜ[R] SymmetricAlgebra.ι R M (x i)) by
        exact map_prod (Algebra.TensorProduct.includeRight :
          SymmetricAlgebra R M →ₐ[R] S ⊗[R] SymmetricAlgebra R M) _ _]
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => SHIGURE.baseChangeSymmetric_tmul_ι S M 1 (x i))
  have hs : s ⊗ₜ[R] (∏ i, SymmetricAlgebra.ι R M (x i)) =
      s • ((1 : S) ⊗ₜ[R] ∏ i, SymmetricAlgebra.ι R M (x i)) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, hprod]

section Tower

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- Restrict scalars along the composite algebra map to compare direct and iterated symmetric
degrees in Proposition 7.9(4). -/
local instance compositeSymmetricModule (n : ℕ) : Module R (SymmetricDegree T (T ⊗[R] M) n) :=
  Module.compHom _ (algebraMap R T)

/-- The restricted action on the final degree satisfies the scalar tower law needed for the
composition test in Proposition 7.9(4). -/
local instance compositeSymmetricTower (n : ℕ) :
    IsScalarTower R T (SymmetricDegree T (T ⊗[R] M) n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Successive scalar extension agrees with the composite extension.

The input is identified using the standard tensor associativity/unit
comparison, and the output using its induced symmetric-power equivalence.
-/
theorem symDegreeBaseChange_comp (n : ℕ) :
    (symPowerCongr (ι := ULift.{u} (Fin n))
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M)).toLinearMap.comp
      ((symDegreeBaseChangeEquiv (R := S) (S := T) (M := S ⊗[R] M) n).toLinearMap.comp
        (((symDegreeBaseChangeEquiv (R := R) (S := S) (M := M) n).baseChange S T _ _).toLinearMap.comp
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T
            (SymmetricDegree R M n)).symm.toLinearMap)) =
      (symDegreeBaseChangeEquiv (R := R) (S := T) (M := M) n).toLinearMap := by
  apply symDegreeScalarTensor_ext (R := R) (S := T) (M := M)
    (N := SymmetricDegree T (T ⊗[R] M) n) n
  intro t x
  change symPowerMap
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap
      (symDegreeBaseChangeEquiv (R := S) (S := T) n
        (((symDegreeBaseChangeEquiv (R := R) (S := S) (M := M) n).baseChange S T _ _)
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T
            (SymmetricDegree R M n)).symm (t ⊗ₜ[R] SymmetricPower.tprod R x)))) =
    symDegreeBaseChangeEquiv (R := R) (S := T) n (t ⊗ₜ[R] SymmetricPower.tprod R x)
  simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, symDegreeBaseChangeEquiv_tmul_tprod, one_smul,
    map_smul, symPowerMap_tprod, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

end Tower

section Projective

variable [Module.Projective R M]

/-- Arbitrary coefficient extension of the intrinsic degree piece on a
projective affine chart. Projectivity after extension is supplied by
`Module.Projective.tensorProduct`; the coefficient ring need not be flat. -/
def degreePieceBaseChangeEquiv (n : ℕ) :
    S ⊗[R] intrinsicDegreePiece R M n ≃ₗ[S]
      intrinsicDegreePiece S (S ⊗[R] M) n :=
  ((symPowerDegreeEquiv (R := R) (M := M) n).symm.baseChange R S _ _).trans
    ((symDegreeBaseChangeEquiv n).trans
      (symPowerDegreeEquiv (R := S) (M := S ⊗[R] M) n))

/-- The intrinsic degree comparison is induced by the actual quotient comparison. -/
theorem degreePieceBaseChangeEquiv_product (n : ℕ) (s : S)
    (x : SymmetricDegree R M n) :
    degreePieceBaseChangeEquiv n (s ⊗ₜ[R] symPowerDegreeEquiv n x) =
      symPowerDegreeEquiv n (symDegreeBaseChangeEquiv n (s ⊗ₜ[R] x)) := by
  simp only [degreePieceBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]

/-- Pure products retain every original factor after arbitrary extension. -/
theorem degreePieceBaseChangeEquiv_tmul_product (n : ℕ) (s : S)
    (x : ULift.{u} (Fin n) → M) :
    (degreePieceBaseChangeEquiv n
      (s ⊗ₜ[R] symPowerDegreeEquiv n (SymmetricPower.tprod R x)) :
        SymmetricAlgebra S (S ⊗[R] M)) =
      s • ∏ i, SymmetricAlgebra.ι S (S ⊗[R] M) ((1 : S) ⊗ₜ[R] x i) := by
  rw [degreePieceBaseChangeEquiv_product, symPowerDegreeEquiv_coe,
    symDegreeBaseChangeEquiv_tmul_tprod, map_smul, symPowerToAlgebra_tprod]

/-- The degree-piece equivalence is the restriction of the existing
whole symmetric-algebra comparison, even for nonflat coefficient maps. -/
theorem degreePieceBaseChangeEquiv_subtype (n : ℕ) :
    (intrinsicDegreePiece S (S ⊗[R] M) n).subtype.comp
      (degreePieceBaseChangeEquiv (R := R) (S := S) (M := M) n).toLinearMap =
    (SHIGURE.baseChangeSymmetric S M).toLinearMap.comp
      ((intrinsicDegreePiece R M n).subtype.baseChange S) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s y
  obtain ⟨x, rfl⟩ := (symPowerDegreeEquiv (R := R) (M := M) n).surjective y
  change (degreePieceBaseChangeEquiv n (s ⊗ₜ[R] symPowerDegreeEquiv n x) :
      SymmetricAlgebra S (S ⊗[R] M)) =
    SHIGURE.baseChangeSymmetric S M (s ⊗ₜ[R] (symPowerDegreeEquiv n x : SymmetricAlgebra R M))
  rw [degreePieceBaseChangeEquiv_product, symPowerDegreeEquiv_coe, symPowerDegreeEquiv_coe]
  exact LinearMap.congr_fun (symDegreeBaseChange_product (R := R) (S := S) (M := M) n)
    (s ⊗ₜ[R] x)

end Projective

end SHIGURE.PolynomialRealizations
