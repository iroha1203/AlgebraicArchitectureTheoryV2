import Formal.SHIGURE.Part5.Geometry.LineLaw

/-!
# 定理D.3　生成元付き実現のチャートの関係イデアル

## Implementation notes

構成6.4 の普遍実現上で各 Law の形式残差を計算する。すべての係数が対応する
関係式の倍数であり、一次係数から関係式そのものを回収できる。幾何点での
零点集合だけでは決まらない冪零元の情報も、イデアルの等式により保持する。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k : Type u} [CommRing k] {m q : ℕ}

/-- 定理D.3 の単項演算の係数を構成6.4 の普遍実現で読むための補題。
本文の可換環と変数の個数から、指定生成元を基底に持つ実現を取る。 -/
theorem scalar_universal (k : Type u) [CommRing k] (m : ℕ) :
    scalar (universalStructure (rank m) k (chart m))
      (freeBasis (rank m) (ChartAmbient k (chart m))) =
      X ∘ (variableEquiv.{u} m).symm := by
  funext i
  exact scalar_assignment k (R := ChartAmbient k (chart m)) X i

/-- 定理D.3 の有限表示の各関係式に対し、構成6.4 が課す係数を計算する補題。
出力座標と単項式は構成6.4 の全添字を走る。 -/
theorem chartResidual_law (F : Fin q → MvPolynomial (Fin m) k) (j : Fin q)
    (b : Fin 1) (d : PolynomialInputCoordinates (sig := signature.{u} m)
      (rank m) [PUnit.unit] →₀ ℕ) :
    chartResidual (rank m) (chart m) (presentation F) (.inr ⟨ULift.up j, b, d⟩) =
      rename (variableEquiv.{u} m).symm (F j) * coeff d (X (coord m)) := by
  change coeff d ((law (F j)).residual (algebraMap k (ChartAmbient k (chart m)))
    (universalStructure (rank m) k (chart m))
    (freeBasis (rank m) (ChartAmbient k (chart m))) b) = _
  rw [residual_law, scalar_universal, coeff_C_mul]
  rfl

/-- 定理D.3 の生成元付き実現の座標環を同定するための補題。
補題D.2 から引き継ぐ可換環上の有限表示に対し、構成6.4 の Law イデアルは
変数の対応を通じて表示の関係イデアルと一致する。 -/
theorem chartLawIdeal_eq_span (F : Fin q → MvPolynomial (Fin m) k) :
    chartLawIdeal (rank m) (chart m) (presentation F) =
      Ideal.span (Set.range (fun j => rename (variableEquiv.{u} m).symm (F j))) := by
  apply le_antisymm
  · rw [chartLawIdeal_le_iff]
    rintro (⟨l, _⟩ | ⟨⟨j⟩, b, d⟩)
    · exact PEmpty.elim l
    · rw [chartResidual_law]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have h := chartResidual_mem (rank m) (chart m) (presentation F)
      (.inr ⟨ULift.up j, 0, Finsupp.single (coord m) 1⟩)
    rw [chartResidual_law, coeff_X, mul_one] at h
    exact h

end SHIGURE.Diagnostic.Line
