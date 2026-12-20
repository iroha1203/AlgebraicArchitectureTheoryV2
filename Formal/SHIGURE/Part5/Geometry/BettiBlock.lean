import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 補題D.4　三項のブロック対角行列と小行列式

## Implementation notes

二つの微分を一つの行列に並べる。局所代表の各項は別の基底を使うため、
添字集合を同一視せず和型にする。特殊化の前に小行列式を切断として作り、
同じ添字で剰余体に移す。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Betti

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  {I J L : Type*} (A : Matrix J I R) (B : Matrix L J R)

/-- 補題D.4 の次数 0, 1 の微分のブロック対角行列。 -/
def block : Matrix (J ⊕ L) (I ⊕ J) R := Matrix.fromBlocks A 0 0 B

/-- 補題D.4 のブロック対角行列への係数準同型の適用は各微分への適用と可換。 -/
theorem map_block (f : R →+* K) : (block A B).map f = block (A.map f) (B.map f) := by
  ext (i | i) (j | j) <;> simp [block]

/-- 補題D.4 の t 次の小行列式。重複した行や列を選んでも非零の条件には寄与しない。 -/
def minor (A : Matrix J I R) {t : ℕ} (r : Fin t → J) (c : Fin t → I) : R :=
  (A.submatrix r c).det

/-- 補題D.4 の小行列式の剰余体での値は特殊化後の小行列式。 -/
theorem map_minor (f : R →+* K) {t : ℕ} (r : Fin t → J) (c : Fin t → I) :
    f (minor A r c) = minor (A.map f) r c :=
  f.map_det (A.submatrix r c)

variable [Fintype I] [Fintype J]

/-- 補題D.4 の三項の特殊化で計算する一次の次元。複体との一致には合成零を使う。 -/
def value (f : R →+* K) : ℕ := Fintype.card J - ((block A B).map f).rank

end SHIGURE.Diagnostic.Betti
