import Formal.SHIGURE.Part4.HomologicalFoundations.JetRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tangents to the truncated line at the origin (Example 12.3)

Implementation notes. As in §12.3 we take the image of the coordinate in
the dual numbers. This lets us use their module operations directly:
pointwise addition of unital algebra maps would not preserve the unit.
`deformationEquivTangent` reconstructs the algebra map from its coordinate,
and `tangentEquiv` computes the free module before passing to a field.
-/

noncomputable section
namespace SHIGURE.Jet
open Polynomial
universe u
variable (k : Type u) [CommRing k]

/-- Evaluation at the origin of the truncated line of positive order. -/
def origin (n : ℕ) (hn : 0 < n) : RingAt k n →ₐ[k] k :=
  AdjoinRoot.liftAlgHom (X ^ n) (Algebra.ofId k k) 0
    (by rw [eval₂_X_pow, zero_pow hn.ne'])

/-- The coordinate vanishes at the origin. -/
theorem origin_eps (n : ℕ) (hn : 0 < n) : origin k n hn (eps k n) = 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The augmentation ideal in the dual numbers consists of scalar multiples of ε. -/
theorem origin_zero_iff (x : RingAt k 2) :
    origin k 2 (by decide) x = 0 ↔ ∃ c : k, x = c • eps k 2 := by
  constructor
  · induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [origin, AdjoinRoot.liftAlgHom_mk, eval₂_at_zero]
      change p.coeff 0 = 0 → _
      intro hp
      obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hp
      refine ⟨q.coeff 0, ?_⟩
      rw [map_mul, AdjoinRoot.mk_X, Algebra.smul_def]
      simpa only [pow_one, eps] using top_mul k 1 q
  · rintro ⟨c, rfl⟩
    rw [map_smul, origin_eps, smul_zero]

/-- Every infinitesimal coordinate satisfies all the relations of order at least two. -/
theorem pow_zero_of_origin_zero {n : ℕ} (hn : 2 ≤ n) {x : RingAt k 2}
    (hx : origin k 2 (by decide) x = 0) : x ^ n = 0 := by
  obtain ⟨c, rfl⟩ := (origin_zero_iff k x).mp hx
  apply pow_eq_zero_of_le hn
  rw [Algebra.smul_def, mul_pow, eps_pow, mul_zero]

/-- The coordinate solutions to the first-order deformation problem for tⁿ = 0 at zero. -/
def originTangent (n : ℕ) (hn : 2 ≤ n) : Submodule k (RingAt k 2) where
  carrier := {x | origin k 2 (by decide) x = 0 ∧ x ^ n = 0}
  zero_mem' := ⟨map_zero _, pow_zero_of_origin_zero k hn (map_zero _)⟩
  add_mem' := by
    intro x y hx hy
    have h : origin k 2 (by decide) (x + y) = 0 := by rw [map_add, hx.1, hy.1, zero_add]
    exact ⟨h, pow_zero_of_origin_zero k hn h⟩
  smul_mem' := by
    intro c x hx
    have h : origin k 2 (by decide) (c • x) = 0 := by rw [map_smul, hx.1, smul_zero]
    exact ⟨h, pow_zero_of_origin_zero k hn h⟩

/-- Actual dual-number points over the origin, with the full reduction equation. -/
abbrev OriginDeformation (n : ℕ) (hn : 0 < n) :=
  {f : RingAt k n →ₐ[k] RingAt k 2 // (origin k 2 (by decide)).comp f = origin k n hn}

/-- Evaluation on t identifies algebra lifts of the origin with the coordinate solutions. -/
def deformationEquivTangent (n : ℕ) (hn : 2 ≤ n) :
    OriginDeformation k n (by omega) ≃ originTangent k n hn where
  toFun f := ⟨f.val (eps k n), by
    constructor
    · change ((origin k 2 (by decide)).comp f.val) (eps k n) = 0
      rw [f.property, origin_eps]
    · rw [← map_pow, eps_pow, map_zero]⟩
  invFun x := ⟨AdjoinRoot.liftAlgHom (X ^ n) (Algebra.ofId k (RingAt k 2)) x.val
    (by rw [eval₂_X_pow]; exact x.property.2), by
      apply AdjoinRoot.algHom_ext
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root]
      exact x.property.1.trans (origin_eps k n (by omega)).symm⟩
  left_inv f := by
    apply Subtype.ext
    apply AdjoinRoot.algHom_ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  right_inv x := Subtype.ext (AdjoinRoot.liftAlgHom_root _ _ _ _)

/-- The forward map records the image of the coordinate in the dual numbers. -/
theorem deformationEquivTangent_apply (n : ℕ) (hn : 2 ≤ n)
    (f : OriginDeformation k n (by omega)) :
    (deformationEquivTangent k n hn f).val = f.val (eps k n) := rfl

/-- The ε coefficient parametrizes the entire tangent module over any base ring. -/
def tangentEquiv (n : ℕ) (hn : 2 ≤ n) : k ≃ₗ[k] originTangent k n hn :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (originTangent k n hn)
    ⟨eps k 2, origin_eps k 2 (by decide), pow_eq_zero_of_le hn (eps_pow k 2)⟩) (by
      constructor
      · intro a b hab
        apply top_injective k 1
        have h : a • eps k 2 = b • eps k 2 := congrArg Subtype.val hab
        simpa only [pow_one, Algebra.smul_def] using h
      · intro x
        obtain ⟨c, hc⟩ := (origin_zero_iff k x.val).mp x.property.1
        exact ⟨c, Subtype.ext hc.symm⟩)

/-- A scalar c gives the first-order coordinate cε, including the point t ↦ ε at c = 1. -/
theorem tangentEquiv_apply (n : ℕ) (hn : 2 ≤ n) (c : k) :
    (tangentEquiv k n hn c).val = c • eps k 2 := rfl

/-- Over a field the tangent at the origin has dimension one in every order n ≥ 2. -/
theorem finrank_originTangent (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K (originTangent K n hn) = 1 :=
  (tangentEquiv K n hn).finrank_eq.symm.trans (Module.finrank_self K)

/-- Example 12.3: the quadratic and cubic laws have the same tangent dimension. -/
theorem square_cube_tangent (K : Type u) [Field K] :
    Module.finrank K (originTangent K 2 (by decide)) = 1 ∧
    Module.finrank K (originTangent K 3 (by decide)) = 1 :=
  ⟨finrank_originTangent K 2 (by decide), finrank_originTangent K 3 (by decide)⟩

/-- The reduced point of either lifting problem corresponds to the same
tangent coefficient 1 in the respective identification with k. -/
theorem common_direction :
    ∃ f : OriginDeformation k 2 (by decide), ∃ g : OriginDeformation k 3 (by decide),
      f.val = AlgHom.id k _ ∧ g.val = reduce k ∧
      deformationEquivTangent k 2 (by decide) f = tangentEquiv k 2 (by decide) 1 ∧
      deformationEquivTangent k 3 (by decide) g = tangentEquiv k 3 (by decide) 1 := by
  have h : (origin k 2 (by decide)).comp (reduce k) = origin k 3 (by decide) := by
    apply AdjoinRoot.algHom_ext
    change origin k 2 (by decide) (reduce k (eps k 3)) = origin k 3 (by decide) (eps k 3)
    rw [reduce_eps, origin_eps, origin_eps]
  refine ⟨⟨AlgHom.id k _, rfl⟩, ⟨reduce k, h⟩, rfl, rfl, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [deformationEquivTangent_apply, tangentEquiv_apply, one_smul]
    rfl
  · rw [deformationEquivTangent_apply, tangentEquiv_apply, one_smul]
    exact reduce_eps k

end SHIGURE.Jet
