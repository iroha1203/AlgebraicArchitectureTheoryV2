import Formal.SHIGURE.Part5.Diagnostics.SpecifiedEdge
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic

/-!
# 例16.21　半整数とねじれの解集合の検査

## Implementation notes

定理16.20 の解集合を係数の二種類の写像に適用する。適合する指定値の間でも解の有無が分かれる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Specified
namespace Edge

/-- 例16.21 の有理化の係数写像。 -/
def rational : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap

/-- 例16.21 の倍写像。 -/
def twice : ZMod 4 →ₗ[ℤ] ZMod 4 := (2 : ℤ) • LinearMap.id

/-- 例16.21 の半整数の指定に解はない。 -/
theorem half_impossible : IsEmpty (Solutions (compare rational) 0 (1/2,1/2)) := by
  constructor
  intro a
  have h := congrArg Prod.fst a.property.2
  change ((a.val.1 : ℤ) : ℚ) = 1 / 2 at h
  have e : a.val.1 * 2 = 1 := by
    exact_mod_cast (eq_div_iff (by decide : (2 : ℚ) ≠ 0)).mp h
  omega

/-- 例16.21 の倍写像は両端 1 の解を持つ。 -/
def ones : Solutions (compare twice) 0 (2,2) :=
  ⟨(1,1),by rw [d_zero,sub_self]; rfl,by rw [compare_zero]; rfl⟩

/-- 例16.21 の両端 1 の解を指定類の原像に使う。 -/
theorem even_zero : obstruction (compare twice) 0 (2,2) (compatible twice 2) = 0 :=
  (classOf_eq_zero_iff _ _ _).mpr ⟨_, solution_d _ _ _ _ ones⟩

end Edge

end SHIGURE.Diagnostic.Specified
