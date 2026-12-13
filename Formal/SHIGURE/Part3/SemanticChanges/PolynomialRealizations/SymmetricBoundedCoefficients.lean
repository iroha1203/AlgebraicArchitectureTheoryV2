import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientModules
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSymmetricDegreeBridge
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Intrinsic symmetric coefficients on a finite free chart

Implementation notes: the input is the actual dual of the finite free module.
The homogeneous equivalence already proved for the actual symmetric quotient
is summed using homogeneous components. The output tensor is distributed over
the finite coordinate product using mathlib's `TensorProduct.piScalarRight`.
No coefficient array or classification equivalence is supplied as an input.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped Classical TensorProduct

variable (R : Type u) [CommRing R] (ι κ : Type u)

/-- Sum the homogeneous pieces through degree d to assemble the bounded polynomial of Proposition
7.9(3). -/
private def boundedHomogeneousSum (d : ℕ) :
    (∀ i : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R i.val) →ₗ[R]
      MvPolynomial.restrictTotalDegree ι R d where
  toFun p := ⟨∑ i, (p i).val, by
    apply Submodule.sum_mem
    intro i _
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    exact (p i).property.totalDegree_le.trans (Nat.le_of_lt_succ i.isLt)⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
  map_smul' r p := by
    apply Subtype.ext
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, Finset.smul_sum, RingHom.id_apply]

/-- Use homogeneous projection at each index through d to recover individual degree coefficients in
Proposition 7.9(3). -/
private def boundedHomogeneousComponents (d : ℕ) :
    MvPolynomial.restrictTotalDegree ι R d →ₗ[R]
      (∀ i : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R i.val) where
  toFun p i := ⟨MvPolynomial.homogeneousComponent i.val p.val,
    MvPolynomial.homogeneousComponent_mem i.val p.val⟩
  map_add' p q := by
    funext i
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r p := by
    funext i
    apply Subtype.ext
    exact map_smul _ _ _

/-- Projection kills the other homogeneous degrees, giving a left inverse to bounded assembly in
Proposition 7.9(3). -/
private theorem homogeneousComponents_sum (d : ℕ)
    (p : ∀ i : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R i.val) :
    boundedHomogeneousComponents R ι d (boundedHomogeneousSum R ι d p) = p := by
  funext j
  apply Subtype.ext
  change MvPolynomial.homogeneousComponent j.val (∑ i, (p i).val) = (p j).val
  rw [map_sum]
  calc
    ∑ i : Fin (d + 1), MvPolynomial.homogeneousComponent j.val (p i).val =
        ∑ i : Fin (d + 1), if i = j then (p j).val else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [MvPolynomial.homogeneousComponent_of_mem (p i).property]
      by_cases h : i = j
      · subst i
        simp only [ite_true]
      · have hval : j.val ≠ i.val := fun hval => h (Fin.ext hval.symm)
        simp only [hval, h, ite_false]
    _ = (p j).val := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The total degree bound excludes higher components, giving the reconstruction direction of
Proposition 7.9(3). -/
private theorem sum_homogeneousComponents (d : ℕ)
    (p : MvPolynomial.restrictTotalDegree ι R d) :
    boundedHomogeneousSum R ι d (boundedHomogeneousComponents R ι d p) = p := by
  apply Subtype.ext
  change (∑ i : Fin (d + 1), MvPolynomial.homogeneousComponent i.val p.val) = p.val
  rw [Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.homogeneousComponent i p.val)]
  have hdeg : p.val.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property
  calc
    ∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i p.val =
        ∑ i ∈ Finset.range (p.val.totalDegree + 1),
          MvPolynomial.homogeneousComponent i p.val := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))
      intro i _ hi
      apply MvPolynomial.homogeneousComponent_eq_zero
      exact Nat.lt_of_succ_le
        (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
    _ = p.val := MvPolynomial.sum_homogeneousComponent p.val

/-- The actual degree pieces up to d assemble to all bounded-total-degree polynomials. -/
def homogeneousBoundedPolynomialEquiv (d : ℕ) :
    (∀ i : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R i.val) ≃ₗ[R]
      MvPolynomial.restrictTotalDegree ι R d :=
  LinearEquiv.ofLinear (boundedHomogeneousSum R ι d) (boundedHomogeneousComponents R ι d)
    (LinearMap.ext (sum_homogeneousComponents R ι d))
    (LinearMap.ext (homogeneousComponents_sum R ι d))

/-- Forward assembly is the original finite sum inside the polynomial algebra. -/
@[simp] theorem homogeneousBoundedPolynomialEquiv_apply (d : ℕ)
    (p : ∀ i : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R i.val) :
    (homogeneousBoundedPolynomialEquiv R ι d p : MvPolynomial ι R) =
      ∑ i, (p i).val := rfl

/-- Inverse extraction uses mathlib's homogeneous component of the original polynomial. -/
@[simp] theorem homogeneousBoundedPolynomialEquiv_symm_apply (d : ℕ)
    (p : MvPolynomial.restrictTotalDegree ι R d) (i : Fin (d + 1)) :
    ((homogeneousBoundedPolynomialEquiv R ι d).symm p i : MvPolynomial ι R) =
      MvPolynomial.homogeneousComponent i.val p.val := rfl

/-- Assembly of a single homogeneous summand preserves its polynomial, identifying each degree in
the chart of Proposition 7.9(3). -/
private theorem homogeneousBoundedPolynomialEquiv_single (d : ℕ) (i : Fin (d + 1))
    (p : MvPolynomial.homogeneousSubmodule ι R i.val) :
    (homogeneousBoundedPolynomialEquiv R ι d (Pi.single i p) : MvPolynomial ι R) = p.val := by
  rw [homogeneousBoundedPolynomialEquiv_apply]
  have h : ∀ j : Fin (d + 1),
      ((Pi.single i p : ∀ k : Fin (d + 1), MvPolynomial.homogeneousSubmodule ι R k.val) j :
        MvPolynomial ι R) =
      if j = i then p.val else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Pi.single_eq_same, ite_true]
    · simp only [Pi.single_eq_of_ne hj, Submodule.coe_zero, hj, ite_false]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [Finite ι]

/-- The genuine dual basis of the original finite free input module. -/
def finiteFreeDualBasis : Module.Basis ι R (Module.Dual R (ι → R)) :=
  (Pi.basisFun R ι).dualBasis

/-- Each dual basis vector is the original coordinate evaluation functional. -/
@[simp] theorem finiteFreeDualBasis_apply (i : ι) (x : ι → R) :
    finiteFreeDualBasis R ι i x = x i := by
  exact (Pi.basisFun R ι).dualBasis_apply i x |>.trans (Pi.basisFun_repr R ι x i)

/-- The intrinsic bounded symmetric dual is equivalent to the actual bounded polynomial module. -/
def boundedSymmetricDualPolynomialEquiv (d : ℕ) :
    BoundedSymmetricDual R (ι → R) d ≃ₗ[R] MvPolynomial.restrictTotalDegree ι R d :=
  (DirectSum.congrLinearEquiv fun i : Fin (d + 1) =>
    homogeneousSymPowerEquiv (finiteFreeDualBasis R ι) i.val) ≪≫ₗ
    DirectSum.linearEquivFunOnFintype R (Fin (d + 1))
      (fun i => MvPolynomial.homogeneousSubmodule ι R i.val) ≪≫ₗ
    homogeneousBoundedPolynomialEquiv R ι d

/-- Each intrinsic homogeneous summand keeps its original free-chart polynomial. -/
theorem boundedSymmetricDualPolynomialEquiv_lof (d : ℕ) (i : Fin (d + 1))
    (x : SymmetricDegree R (Module.Dual R (ι → R)) i.val) :
    (boundedSymmetricDualPolynomialEquiv R ι d
      (DirectSum.lof R (Fin (d + 1))
        (fun i => SymmetricDegree R (Module.Dual R (ι → R)) i.val) i x) :
      MvPolynomial ι R) =
        (homogeneousSymPowerEquiv (finiteFreeDualBasis R ι) i.val x : MvPolynomial ι R) := by
  change (homogeneousBoundedPolynomialEquiv R ι d
    (DirectSum.linearEquivFunOnFintype R (Fin (d + 1)) _
      (DirectSum.lmap (fun i => (homogeneousSymPowerEquiv
        (finiteFreeDualBasis R ι) i.val).toLinearMap) (DirectSum.lof R _ _ i x))) :
      MvPolynomial ι R) = _
  rw [DirectSum.lmap_lof, DirectSum.linearEquivFunOnFintype_lof,
    homogeneousBoundedPolynomialEquiv_single]
  rfl

variable [Finite κ]

/-- Proposition 7.9's intrinsic input-dual/output tensor gives every bounded output polynomial. -/
def symmetricCoefficientPolynomialEquiv (d : ℕ) :
    SymmetricCoefficientModule R (ι → R) (κ → R) d ≃ₗ[R]
      (κ → MvPolynomial.restrictTotalDegree ι R d) := by
  letI := Fintype.ofFinite κ
  exact TensorProduct.comm R _ _ ≪≫ₗ
    TensorProduct.piScalarRight R R (BoundedSymmetricDual R (ι → R) d) κ ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => boundedSymmetricDualPolynomialEquiv R ι d)

/-- Output coordinates and intrinsic tensors retain their bilinear generator readout. -/
theorem symmetricCoefficientPolynomialEquiv_tmul (d : ℕ) (y : κ → R)
    (x : BoundedSymmetricDual R (ι → R) d) (j : κ) :
    symmetricCoefficientPolynomialEquiv R ι κ d (y ⊗ₜ[R] x) j =
      y j • boundedSymmetricDualPolynomialEquiv R ι d x := by
  letI := Fintype.ofFinite κ
  change boundedSymmetricDualPolynomialEquiv R ι d
    (TensorProduct.piScalarRightHom R R _ κ (x ⊗ₜ[R] y) j) = _
  rw [TensorProduct.piScalarRightHom_tmul, map_smul]

end SHIGURE.PolynomialRealizations
