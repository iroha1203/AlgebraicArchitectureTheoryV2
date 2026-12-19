import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# 補題C.6　整数基底で測る格子体積

## Implementation notes

全格子は Mathlib の離散な整数部分加群と IsZLattice で扱う。部分格子についても周囲の内積で Gram 行列を取れば、自身の実線形包の中で測る体積を同じ定義で扱える。整数基底の存在は離散性と有限次元性から得る。
-/

open Module Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- 補題C.6 の基底体積。有限個のベクトルの Gram 行列式の平方根。 -/
def content {I : Type*} [Fintype I] [DecidableEq I] (v : I → E) : ℝ :=
  Real.sqrt (Matrix.gram ℝ v).det

omit [FiniteDimensional ℝ E] in
/-- 補題C.6 の基底体積の計算式。 -/
theorem content_eq {I : Type*} [Fintype I] [DecidableEq I] (v : I → E) :
    content v = Real.sqrt (Matrix.gram ℝ v).det := rfl

/-- 補題C.6 の格子体積。付録 C.6 に従い離散部分加群の整数基底で定義する。 -/
def volume : ℝ := content fun i => (finBasis ℤ L i : E)

/-- 補題C.6 の格子体積は標準的に選んだ整数基底の体積。 -/
theorem volume_eq : volume L = content (fun i => (finBasis ℤ L i : E)) := rfl

omit [FiniteDimensional ℝ E] in
/-- 補題C.6 の空基底の体積は 1。 -/
theorem content_empty {I : Type*} [Fintype I] [DecidableEq I] [IsEmpty I] (v : I → E) :
    content v = 1 := by
  rw [content_eq, Matrix.det_isEmpty, Real.sqrt_one]

/-- 補題C.6 の零次元の体積。 -/
theorem volume_zero [Subsingleton L] : volume L = 1 := by
  haveI : IsEmpty (Fin (finrank ℤ L)) := by rw [finrank_zero_of_subsingleton]; infer_instance
  exact content_empty _

omit [FiniteDimensional ℝ E] in
/-- 補題C.6 の実独立な有限族の体積は正。 -/
theorem content_pos {I : Type*} [Fintype I] [DecidableEq I] (v : I → E)
    (h : LinearIndependent ℝ v) : 0 < content v :=
  Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent h).det_pos

end SHIGURE.IntegerRegulator.Lattice
