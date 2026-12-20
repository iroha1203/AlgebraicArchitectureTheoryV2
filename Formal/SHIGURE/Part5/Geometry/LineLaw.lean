import Formal.SHIGURE.Part5.Geometry.LinePolynomial

/-!
# 定理D.3　実現に課す多項式の零条件

## Implementation notes

第6章の Law は係数代数のすべての拡大で検査する。基底に対する形式的な残差に移し、
唯一の入力変数の一次係数を回収して、元の関係式の値が零であることと同値にする。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {m : ℕ} {k R : Type u}

variable [CommRing k] [CommRing R] [Algebra k R]
  (p : MvPolynomial (Fin m) k) (M : TensorStructure R (signature m))
  (b : ∀ s, Module.Basis (Fin (rank m s)) R (M.carrier s))

/-- 定理D.3 の Law の形式残差。階数一なので出力座標は一つである。 -/
theorem residual_law (j : Fin 1) :
    (law p).residual (algebraMap k R) M b j = C (aeval (scalar M b) p) * X (coord m) := by
  rw [Subsingleton.elim j 0, PolynomialLaw.residual_apply]
  change (term p).expand (algebraMap k R) M b 0 - 0 = _
  rw [expand_term, sub_zero]

/-- 定理D.3 の原始 Law の成立条件。全拡大にわたる評価を一つの係数で検査する。 -/
theorem holds_iff :
    (law p).Holds (algebraMap k R) M ↔ aeval (scalar M b) p = 0 := by
  rw [PolynomialLaw.holds_iff_residual_eq_zero _ _ _ b]
  constructor
  · intro h
    have e := congrArg (coeff (Finsupp.single (coord m) 1)) (h 0)
    rw [residual_law, coeff_C_mul, coeff_X, mul_one, coeff_zero] at e
    exact e
  · intro h j
    rw [residual_law, h, map_zero, zero_mul]

end SHIGURE.Diagnostic.Line
