import Formal.SHIGURE.Part5.Arithmetic.Residue

/-!
# 定理C.5　合同解の誤差から整数解への補正

## Implementation notes

中国剰余定理で得た代表 `a` と商 `y` は等式 `z - Aa = g y` を介して使う。
実調和射影の消滅を §C.5 の実像への所属で扱えば、標数零の体上で
元の解から `a` を引いて `g` で割るだけで、補題C.4 の入力が得られる。
次の微分に関する閉性は整数上だけで成立するので、像の仮定と独立に示す。
-/

open Matrix
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (A : Matrix J I ℤ) (z : J → ℤ) (a : I → ℤ) (y : J → ℤ)

/-- 定理C.5 の誤差の閉性。有限整数基底での複体条件 `hBA` とコサイクル条件
`hz` を合同解から得た等式 `hy` に適用し、補題C.4 の法の正値性を使う。 -/
theorem residual_closed (hy : z - A *ᵥ a = (modulus A : ℤ) • y)
    {K : Type*} (B : Matrix K J ℤ) (hBA : B * A = 0) (hz : B *ᵥ z = 0) :
    B *ᵥ y = 0 := by
  have hg : (modulus A : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos A).ne'
  have hb := congrArg (fun w => B *ᵥ w) hy
  dsimp only at hb
  rw [Matrix.mulVec_sub, hz, Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec,
    sub_zero, Matrix.mulVec_smul] at hb
  exact (smul_eq_zero.mp hb.symm).resolve_left hg

/-- 定理C.5 の補正に使う像への所属。§C.5 の実像条件 `h` を標数零の体に
一般化し、合同解から得た等式 `hy` から商 `y` の原像を具体的に与える。 -/
theorem residual_in_range (hy : z - A *ᵥ a = (modulus A : ℤ) • y)
    {R : Type*} [Field R] [CharZero R]
    (h : ∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) :
    ∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (y j : R) := by
  obtain ⟨x, hx⟩ := h
  have hg : (modulus A : R) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos A).ne'
  refine ⟨(modulus A : R)⁻¹ • (x - Int.castRingHom R ∘ a), ?_⟩
  rw [Matrix.mulVec_smul, inv_smul_eq_iff₀ hg, Matrix.mulVec_sub, hx]
  funext j
  rw [Pi.sub_apply, ← RingHom.map_mulVec]
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.coe_castRingHom] using congrArg (Int.cast (R := R)) (congrFun hy j)

/-- 定理C.5 の整数解復元の補正段階。有限整数基底での合同解の等式 `hy` と
§C.5 の実像条件を標数零の体上で表した `h` から、補題C.4 の `repair` を
商に施して整数解を得る。 -/
theorem correction_spec (hy : z - A *ᵥ a = (modulus A : ℤ) • y)
    {R : Type*} [Field R] [CharZero R]
    (h : ∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) :
    A *ᵥ (a + repair A y) = z := by
  rw [Matrix.mulVec_add, repair_of_range A y (residual_in_range A z a y hy h),
    ← hy, add_sub_cancel]

end SHIGURE.IntegerRegulator
