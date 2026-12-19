import Formal.SHIGURE.Part5.Arithmetic.Based
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Real.Basic

/-!
# 補題C.4　実係数の微分像と整数コホモロジーのねじれ

## Implementation notes

付録 C.5 の連続二項の有限整数基底を使い、定義16.1 のコホモロジーの類の
整数倍を行列方程式で判定する。実数解からは行消去による分母の選択を経ず、
補題C.4 の修復多項式で直接、全てのねじれ類に共通の消去整数を得る。
逆方向では各類を消す任意の非零整数で原像を割る。
-/

open Matrix CategoryTheory
universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))

/-- 補題C.4 のねじれ判定を支える `classOf` の API。付録 C.5 の整数コサイクルと
有限整数基底に対し、任意の整数倍の消滅を直前の微分の座標で調べる。 -/
theorem smul_class_zero_iff_matrix (z : LinearMap.ker (C.d n (n+1)).hom) (m : ℤ) :
    m • classOf C n z = 0 ↔ ∃ x, differential C n a b *ᵥ x = m • b.equivFun z.val := by
  rw [← map_zsmul, class_zero_iff_matrix C n a b, ← map_zsmul]
  rfl

/-- 補題C.4 の消去整数を代表に適用する補題。付録 C.5 の整数基底において
コサイクルが実微分の像にあれば、修復多項式がその整数倍の原像を与える。 -/
theorem modulus_smul_classOf_eq_zero_of_real_range [DecidableEq J]
    (z : LinearMap.ker (C.d n (n+1)).hom)
    (h : ∃ x : I → ℝ, (differential C n a b).map (Int.castRingHom ℝ) *ᵥ x =
      fun j => (b.equivFun z.val j : ℝ)) :
    (modulus (differential C n a b) : ℤ) • classOf C n z = 0 :=
  (smul_class_zero_iff_matrix C n a b z _).mpr ⟨_, repair_of_range _ _ h⟩

/-- 付録 C.5、補題C.4 のねじれ判定。有限整数基底を指定した微分と
整数コサイクルに対し、定義16.1 の類がねじれ元であることを実像で判定する。 -/
theorem classOf_mem_torsion_iff_real_range (z : LinearMap.ker (C.d n (n+1)).hom) :
    classOf C n z ∈ Submodule.torsion ℤ _ ↔
      ∃ x : I → ℝ, (differential C n a b).map (Int.castRingHom ℝ) *ᵥ x =
        fun j => (b.equivFun z.val j : ℝ) := by
  constructor
  · rintro ⟨m, hm⟩
    have hm' := (int_smul_eq_zsmul (C.homology n).isModule m.val (classOf C n z)).symm.trans hm
    obtain ⟨x, hx⟩ := (smul_class_zero_iff_matrix C n a b z m.val).mp hm'
    have hne : (m.val : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero m)
    refine ⟨(m.val : ℝ)⁻¹ • (Int.castRingHom ℝ ∘ x), ?_⟩
    rw [Matrix.mulVec_smul, inv_smul_eq_iff₀ hne]
    funext j
    rw [← RingHom.map_mulVec, hx]
    simp only [Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]
  · intro h
    classical
    have hg : (modulus (differential C n a b) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (modulus_pos _).ne'
    refine ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hg⟩, ?_⟩
    refine (int_smul_eq_zsmul (C.homology n).isModule (modulus (differential C n a b)) _).trans ?_
    exact modulus_smul_classOf_eq_zero_of_real_range C n a b z h

/-- 補題C.4 の一様なねじれ上界。付録 C.5 の有限整数基底から得た同じ正整数が、
次数 n の整数コホモロジーの任意のねじれ元を消す。 -/
theorem modulus_smul_eq_zero_of_mem_torsion [DecidableEq J] (t : C.homology n)
    (ht : t ∈ Submodule.torsion ℤ _) :
    (modulus (differential C n a b) : ℤ) • t = 0 := by
  obtain ⟨z, rfl⟩ := classOf_surjective C n t
  exact modulus_smul_classOf_eq_zero_of_real_range C n a b z
    ((classOf_mem_torsion_iff_real_range C n a b z).mp ht)

end SHIGURE.IntegerRegulator
