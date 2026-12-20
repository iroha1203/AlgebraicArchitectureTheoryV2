import Formal.SHIGURE.Part5.Numbering.NumberQuadratic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# 例D.10・定理16.32　Laurent 多項式環の付値と大域切断

## Implementation notes

分母を同じ t の冪で払って、原点での付値を多項式の最低次数で測る。これなら標数に依存せず
平方の付値の偶奇を比較できる。同じ基底で分裂する式の相異なる二切断も示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable (k : Type u) [Field k]

/-- 例D.10 の基底の可逆な座標。 -/
abbrev parameter : LaurentPolynomial k := LaurentPolynomial.T 1

/-- 例D.10 の座標は零にならない。 -/
theorem parameter_unit : IsUnit (parameter k) := LaurentPolynomial.isUnit_T _

/-- 例D.10 の付値の矛盾。原点での付値が 1 の元は平方にならない。 -/
theorem sq_ne_parameter (a : LaurentPolynomial k) : a ^ 2 ≠ parameter k := by
  intro ha
  obtain ⟨n, f, hf⟩ := a.exists_T_pow
  have he : f ^ 2 = X ^ (1 + n + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_pow, hf, mul_pow, ha, pow_two, Polynomial.toLaurent_X_pow,
      ← LaurentPolynomial.T_add, parameter, ← LaurentPolynomial.T_add]
    simp [add_assoc]
  have hn : f ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at he
    exact (pow_ne_zero _ X_ne_zero) he.symm
  have e := congrArg natTrailingDegree he
  rw [pow_two, natTrailingDegree_mul hn hn, natTrailingDegree_X_pow] at e
  omega

/-- 例D.10 の同一基底で分裂する式には異なる二切断があり、平方根の式には切断がない。 -/
theorem section_test :
    (∃ s t : Section (projection (separated (parameter k))), s ≠ t) ∧
      IsEmpty (Section (projection (radical (parameter k)))) := by
  let e := separatedSections (parameter k)
  refine ⟨⟨e.symm ⟨0, Or.inl rfl⟩, e.symm ⟨parameter k, Or.inr rfl⟩, fun h =>
    (parameter_unit k).ne_zero (congrArg Subtype.val (e.symm.injective h)).symm⟩, ⟨fun s => ?_⟩⟩
  exact sq_ne_parameter k _ (radicalSections (parameter k) s).property

end SHIGURE.Diagnostic.Numbering
