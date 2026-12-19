import Formal.SHIGURE.Part5.Arithmetic.RepairIdentity

/-!
# 補題C.4　係数変更後の解から整数修復を構成する

## Implementation notes

整数行列の恒等式を同じ基底で係数環に写す。係数環での解は恒等式の適用にだけ
使うので、整数に戻す際は標数零による単射性で足りる。逆に体上では正整数
`modulus A` で割った解を明示し、有理数と実数の両方に使えるようにする。
-/

open Matrix
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix J I ℤ)

/-- 補題C.4 の有限整数行列の修復恒等式を任意の可換環に写したもの。
この段階では標数や分母の可逆性を仮定しない。 -/
theorem map_repairMatrix_mul (R : Type*) [CommRing R] :
    (A * repairMatrix A).map (Int.castRingHom R) * A.map (Int.castRingHom R) =
      (modulus A : R) • A.map (Int.castRingHom R) := by
  rw [← Matrix.map_mul, repairMatrix_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]

/-- 補題C.4 の実像への所属から得る整数修復。有限整数行列と整数ベクトルに
対する同じ証明が、整数の埋め込まれる任意の標数零可換環で成り立つ。 -/
theorem repair_of_range (z : J → ℤ) {R : Type*} [CommRing R] [CharZero R]
    (h : ∃ x : I → R, (A.map (Int.castRingHom R)) *ᵥ x = fun j => (z j : R)) :
    A *ᵥ repair A z = (modulus A : ℤ) • z := by
  obtain ⟨x, hx⟩ := h
  rw [repair_eq, Matrix.mulVec_mulVec]
  funext j
  apply Int.cast_injective (α := R)
  change (Int.castRingHom R) (((A * repairMatrix A) *ᵥ z) j) = _
  rw [RingHom.map_mulVec]
  have he : Int.castRingHom R ∘ z = (A.map (Int.castRingHom R)) *ᵥ x := hx.symm
  rw [he, Matrix.mulVec_mulVec, map_repairMatrix_mul, Matrix.smul_mulVec, hx]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- 補題C.4 の明示解。有限整数行列の修復等式が成り立てば、標数零の体上で
修復の各成分を正整数 `modulus A` で割ると元の方程式が解ける。 -/
theorem repair_div_modulus (z : J → ℤ) (R : Type*) [Field R] [CharZero R]
    (h : A *ᵥ repair A z = (modulus A : ℤ) • z) :
    A.map (Int.castRingHom R) *ᵥ (fun i => (repair A z i : R) / (modulus A : R)) =
      fun j => (z j : R) := by
  have hg : (modulus A : R) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos A).ne'
  have he : A.map (Int.castRingHom R) *ᵥ (Int.castRingHom R ∘ repair A z) =
      (modulus A : R) • (fun j => (z j : R)) := by
    funext j
    rw [← RingHom.map_mulVec, h]
    simp only [Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hx : (fun i => (repair A z i : R) / (modulus A : R)) =
      (modulus A : R)⁻¹ • (Int.castRingHom R ∘ repair A z) := by
    funext i
    exact div_eq_inv_mul _ _
  rw [hx, Matrix.mulVec_smul, he, inv_smul_smul₀ hg]

/-- 補題C.4 の像判定。標数零の体では整数修復を正整数で割ることができ、
有理数上でも実数上でも同じ整数等式で像への所属が決まる。 -/
theorem range_iff_repair (z : J → ℤ) (R : Type*) [Field R] [CharZero R] :
    (∃ x : I → R, (A.map (Int.castRingHom R)) *ᵥ x = fun j => (z j : R)) ↔
      A *ᵥ repair A z = (modulus A : ℤ) • z := by
  exact ⟨repair_of_range A z, fun h => ⟨_, repair_div_modulus A z R h⟩⟩

end SHIGURE.IntegerRegulator
