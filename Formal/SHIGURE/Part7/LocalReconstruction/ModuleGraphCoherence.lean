import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphBaseChange
import Formal.SHIGURE.Part2.Tensor.ScalarChange

/-! # Coherence on graph-generated modules (Theorem 22.2a)

## Implementation notes

All composites are linear in the outer coefficients. Agreement on iterated
generators therefore suffices, by repeated use of the universal property.
This checks coherence on every class in the quotient, without assuming
that an arbitrary element is a single pure tensor.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.PresentedExtension

open TensorRealization
open scoped TensorProduct

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (M : Type u) [AddCommGroup M] [Module R M]

/-- Comparison for an identity coefficient change. -/
def unit : Presented R R M ≃ₗ[R] M :=
  (tensorEquiv R R M).trans scalarUnit

/-- The unit sends each generator to its original carrier element. -/
@[simp] theorem unit_point (x : M) : unit R M (point R R M x) = x := by
  rw [unit, LinearEquiv.trans_apply, tensorEquiv_point, scalarUnit_tmul, one_smul]

/-- Change twice or use the composite ring map. -/
def tower : Presented S T (Presented R S M) ≃ₗ[T] Presented R T M :=
  (tensorEquiv S T (Presented R S M)).trans
    (((tensorEquiv R S M).baseChange S T _ _).trans
      (scalarTower.trans (tensorEquiv R T M).symm))

/-- The comparison on iterated graph generators removes the inner pair of brackets. -/
@[simp] theorem tower_point (x : M) :
    tower R S T M (point S T _ (point R S M x)) = point R T M x := by
  simp only [tower, LinearEquiv.trans_apply, tensorEquiv_point,
    LinearEquiv.baseChange_tmul, scalarTower_tmul, one_smul, tensorEquiv_symm_tmul]

/-- On the weighted generators the second coefficient multiplies the image of the first. -/
theorem tower_smul (t : T) (s : S) (x : M) :
    tower R S T M (t • point S T _ (s • point R S M x)) =
      (algebraMap S T s * t) • point R T M x := by
  rw [point_smul, map_smul, map_smul, tower_point, smul_smul, mul_comm]

/-- The comparison intertwines the actual native tower of tensor products. -/
theorem tower_tensor (z : Presented S T (Presented R S M)) :
    tensorEquiv R T M (tower R S T M z) =
      scalarTower (((tensorEquiv R S M).baseChange S T _ _)
        (tensorEquiv S T (Presented R S M) z)) := by
  simp only [tower, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

variable {M}

omit [Algebra R T] [IsScalarTower R S T] in
/-- Comparing arbitrary maps after two changes only requires testing the double generators. -/
theorem ext_two {N : Type u} [AddCommGroup N] [Module T N]
    {f g : Presented S T (Presented R S M) →ₗ[T] N}
    (h : ∀ x, f (point S T _ (point R S M x)) = g (point S T _ (point R S M x))) :
    f = g := by
  apply hom_ext T
  intro y
  letI := Module.compHom N (algebraMap S T)
  letI : IsScalarTower S T N := IsScalarTower.of_compHom S T N
  have e : (f.restrictScalars S).comp (insert S T (Presented R S M)) =
      (g.restrictScalars S).comp (insert S T (Presented R S M)) := hom_ext S h
  exact LinearMap.congr_fun e y

/-- The comparison for identity change is natural in every comparison. -/
theorem unit_natural {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (unit R N).toLinearMap.comp (map R f) = f.comp (unit R M).toLinearMap := by
  apply hom_ext R
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_point, unit_point]

/-- Consecutive scalar changes commute with all comparisons, including noninvertible ones. -/
theorem tower_natural {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (tower R S T N).toLinearMap.comp (map T (map S f)) =
      (map T f).comp (tower R S T M).toLinearMap := by
  apply ext_two R S T
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_point, tower_point]

variable (M)

/-- An identity change in the first position cancels by the original module unit. -/
theorem unit_first :
    (tower R R S M).toLinearMap = map S (unit R M).toLinearMap := by
  apply ext_two R R S
  intro x
  simp only [LinearEquiv.coe_coe, tower_point, map_point, unit_point]

/-- An identity change in the second position cancels by the new module unit. -/
theorem unit_second :
    (tower R S S M).toLinearMap = (unit S (Presented R S M)).toLinearMap := by
  apply ext_two R S S
  intro x
  simp only [LinearEquiv.coe_coe, tower_point, unit_point]

variable (U : Type u) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
    [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- Both orders of comparison for three coefficient changes yield the same linear map. -/
theorem tower_three :
    (tower R T U M).toLinearMap.comp (map U (tower R S T M).toLinearMap) =
      (tower R S U M).toLinearMap.comp (tower S T U (Presented R S M)).toLinearMap := by
  apply ext_two S T U
  intro y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_point, tower_point]
  induction y using induction S with
  | zero => simp only [point_zero, map_zero]
  | add y z hy hz => simp only [point_add, map_add, hy, hz]
  | single s x =>
    simp only [point_smul, map_smul, tower_point]
    rw [← IsScalarTower.algebraMap_apply S T U s]

end SHIGURE.Reconstruction.PresentedExtension
