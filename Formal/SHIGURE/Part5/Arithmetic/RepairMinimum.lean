import Formal.SHIGURE.Part5.Arithmetic.RepairSolution
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 補題C.4　標準内積での有理修復の最小性

## Implementation notes

付録 C.5 の整数基底を有限な添字型で表し、行列作用には座標関数を使う。
関数空間の既定のノルムは上限ノルムなので、内積とノルムを取るときは
`WithLp.toLp 2` で同じ座標を `EuclideanSpace` に移す。転置像の元を
修復公式から明示し、核との直交性とピタゴラスの定理で等号条件まで求める。
行添字の等号判定は特性多項式の計算に使い、古典論でも得られる。
-/

open Matrix WithLp
open scoped InnerProductSpace
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (A : Matrix J I ℤ) (z : J → ℤ)

/-- 補題C.4 の `rationalRepair` の係数変更。有限整数行列と整数右辺に対し
有理数で割ってから実数に写す計算を、実数上のスカラー倍に移す。 -/
theorem rationalRepair_cast :
    (fun i => (rationalRepair A z i : ℝ)) =
      (modulus A : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ repair A z) := by
  funext i
  rw [rationalRepair, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_inv_mul]
  rfl

/-- 補題C.4 の転置像への所属。有限整数行列と任意の整数右辺について、
修復行列の左因子から転置による原像を与える。 -/
theorem rationalRepair_mem_range_transpose :
    ∃ y : J → ℝ, (A.map (Int.castRingHom ℝ))ᵀ *ᵥ y =
      fun i => (rationalRepair A z i : ℝ) := by
  rw [rationalRepair_cast, repair_eq, repairMatrix_eq, ← Matrix.mulVec_mulVec]
  generalize (Polynomial.aeval (gram A) (correction A)) *ᵥ z = w
  refine ⟨(modulus A : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ w), ?_⟩
  rw [Matrix.mulVec_smul, ← Matrix.transpose_map]
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, ← RingHom.map_mulVec]
  rfl

/-- 補題C.4 の直交性。有限整数行列の実核の任意の元に対し、
転置を標準内積の他方へ移すと内積が消える。 -/
theorem rationalRepair_inner_eq_zero (v : I → ℝ)
    (hv : A.map (Int.castRingHom ℝ) *ᵥ v = 0) :
    ⟪toLp 2 v, toLp 2 (fun i => (rationalRepair A z i : ℝ))⟫_ℝ = 0 := by
  obtain ⟨y, hy⟩ := rationalRepair_mem_range_transpose A z
  rw [← hy, EuclideanSpace.inner_toLp_toLp, star_trivial, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, hv, dotProduct_zero]

/-- 補題C.4 の実数上の修復等式。本文の調和射影の消滅に対応する実像への
所属から `repair_of_range` で整数修復を得て、正整数で割る。 -/
theorem rationalRepair_cast_of_range
    (h : ∃ x : I → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = fun j => (z j : ℝ)) :
    A.map (Int.castRingHom ℝ) *ᵥ (fun i => (rationalRepair A z i : ℝ)) =
      fun j => (z j : ℝ) := by
  simp only [rationalRepair, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact repair_div_modulus A z ℝ (repair_of_range A z h)

/-- 補題C.4 の最小性を支える二乗和の公式。本文の方程式の任意の実数解と
有理修復の差は実核に入るので、標準内積で直交分解が得られる。 -/
theorem rationalRepair_norm_sq (x : I → ℝ)
    (hx : A.map (Int.castRingHom ℝ) *ᵥ x = fun j => (z j : ℝ)) :
    ‖toLp 2 x‖ ^ 2 =
      ‖toLp 2 (x - fun i => (rationalRepair A z i : ℝ))‖ ^ 2 +
      ‖toLp 2 (fun i => (rationalRepair A z i : ℝ))‖ ^ 2 := by
  have hv := rationalRepair_inner_eq_zero A z (x - fun i => (rationalRepair A z i : ℝ))
    (by rw [Matrix.mulVec_sub, hx, rationalRepair_cast_of_range A z ⟨x, hx⟩, sub_self])
  simpa only [toLp_sub, sub_add_cancel, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_real hv

/-- 補題C.4 の最小ノルム解。整数右辺が実像に属するとき、明示した有理修復の
実数化は方程式を解き、標準ノルムがこれと等しい実数解はこの解に限られる。 -/
theorem rationalRepair_minimum
    (h : ∃ x : I → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = fun j => (z j : ℝ)) :
    let a := fun i => (rationalRepair A z i : ℝ)
    A.map (Int.castRingHom ℝ) *ᵥ a = (fun j => (z j : ℝ)) ∧
    ∀ x : I → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = (fun j => (z j : ℝ)) →
      ‖toLp 2 a‖ ≤ ‖toLp 2 x‖ ∧ (‖toLp 2 x‖ = ‖toLp 2 a‖ ↔ x = a) := by
  intro a
  refine ⟨rationalRepair_cast_of_range A z h, ?_⟩
  intro x hx
  have he := rationalRepair_norm_sq A z x hx
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · constructor
    · intro hnorm
      rw [hnorm, eq_comm, add_eq_right, sq_eq_zero_iff, norm_eq_zero, toLp_eq_zero,
        sub_eq_zero] at he
      exact he
    · rintro rfl
      rfl

end SHIGURE.IntegerRegulator
