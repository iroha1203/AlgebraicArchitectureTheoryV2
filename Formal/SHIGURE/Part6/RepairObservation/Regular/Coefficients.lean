import Formal.SHIGURE.Part6.RepairObservation.Regular.Translation

/-! # Signed coefficients of the scoped repair equation

## Implementation notes

Use paired indices to place each array of states in the domain or
codomain of a matrix. The differential is first computed on *all* edge
coordinates. A scope will select a submatrix of this common map and
will leave the two coefficients of the right hand side untouched.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular
open Matrix Network
universe w t r s

/-- Group a vector indexed by pairs into its state vector at each cell. -/
def groupByCell (R X A : Type*) [CommRing R] :
    (X × A → R) ≃ₗ[R] (X → A → R) where
  __ := Equiv.curry X A R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Data
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U I N A J : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  (D : Data R I N A J K)

/-- The signed input coefficient B = -Cᵢₙ in (21.9). -/
def rhsMatrix : Matrix (K.F × A) N R :=
  LinearMap.toMatrix'
    ((groupByCell R K.F A).symm.toLinearMap.comp (-D.network.defectMap))

/-- The constant b₀ = -δ₀ in (21.9). -/
def rhsConstant : K.F × A → R := (groupByCell R K.F A).symm (-D.network.delta 0)

/-- The two coefficients add up to the negative of the actual defect. -/
theorem rhs_apply (v : N → R) :
    groupByCell R K.F A (D.rhsConstant + D.rhsMatrix *ᵥ v) = -D.network.delta v := by
  rw [rhsConstant, rhsMatrix, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    map_add, LinearEquiv.apply_symm_apply, D.network.delta_affine v,
    ← D.network.delta_zero, neg_add]
  exact congrArg (-D.network.delta 0 + ·) ((groupByCell R K.F A).apply_symm_apply (-D.network.defectMap v))

/-- The signed constant specializes along any ring homomorphism. -/
theorem rhsConstant_map (φ : R →+* U) :
    (D.change φ).rhsConstant = φ ∘ D.rhsConstant := by
  funext p
  exact ((map_neg φ _).trans (congrArg Neg.neg
    (congrFun (congrFun (D.map_delta_zero φ) p.1) p.2))).symm

/-- The signed input coefficient specializes entry by entry. -/
theorem rhsMatrix_map (φ : R →+* U) :
    (D.change φ).rhsMatrix = D.rhsMatrix.map φ := by
  apply matrix_map
  intro v
  funext p
  exact (map_neg φ _).trans (congrArg Neg.neg
    (congrFun (congrFun (D.map_defectMap φ v) p.1) p.2))

variable [Fintype (Edge V)] [DecidableEq (Edge V)]

/-- The degree-one differential on the entire edge array, computed from
the same edge transports as the signed defect. -/
def differential : Matrix (K.F × A) (Edge V × A) R :=
  LinearMap.toMatrix' ((groupByCell R K.F A).symm.toLinearMap.comp
    ((faceMap D.network.M K).comp (groupByCell R (Edge V) A).toLinearMap))

/-- Each specialization forms the same common differential on paths. -/
theorem differential_map (φ : R →+* U) :
    (D.change φ).differential = D.differential.map φ := by
  apply matrix_map
  intro h
  have hm := map_faceMap D.network.M K (D.change φ).network.M (castVec φ A)
    (D.map_M φ) (groupByCell R (Edge V) A h)
  funext p
  exact congrFun (congrFun hm p.1) p.2

end Data
end SHIGURE.Ariadne.Regular
