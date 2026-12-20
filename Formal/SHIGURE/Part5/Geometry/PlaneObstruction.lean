import Formal.SHIGURE.Part5.Geometry.PlanePoints
import Formal.SHIGURE.Part5.Geometry.BettiUpper

/-!
# 命題D.5　全点での導来ファイバーによる実現不能性

## Implementation notes

全点での等式には直線の生成点も含まれる。原点での次元が 1 未満なら、
上半連続性によりこの開条件は生成点にも成り立つ。
-/

open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
namespace SHIGURE.Diagnostic.Plane

/-- 命題D.5 の指定関数は上半連続ではない。 -/
theorem not_upperSemicontinuous : ¬ UpperSemicontinuous beta := by
  intro h
  have ho := upperSemicontinuous_iff_isOpen_preimage.mp h 1
  have hx : origin ∈ beta ⁻¹' Set.Iio 1 := show beta origin < 1 by rw [beta_origin]; decide
  have hy : beta generic < 1 := specializes.mem_open ho hx
  exact (Nat.lt_irrefl 1) (beta_generic ▸ hy)

/-- 命題D.5 の非存在。全点での導来ファイバーの一次次元の一致を排除する。 -/
theorem no_pseudoCoherent (E : CochainComplex (Spec (.of Coord)).Modules ℤ)
    (h : Betti.PseudoCoherent E) : ¬ ∀ x, Betti.betti h x = beta x := by
  intro e
  apply not_upperSemicontinuous
  rw [← funext e]
  exact Betti.upperSemicontinuous_betti h

/-- 命題D.5 の完全複体への適用。下の有界性を落としても非存在となる。 -/
theorem no_perfect (E : CochainComplex (Spec (.of Coord)).Modules ℤ)
    (h : Betti.Perfect E) : ¬ ∀ x, Betti.betti h.pseudoCoherent x = beta x :=
  no_pseudoCoherent E h.pseudoCoherent

end SHIGURE.Diagnostic.Plane
