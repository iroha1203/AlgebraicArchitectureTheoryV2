import Formal.SHIGURE.Part5.Geometry.LineRing

/-!
# 定理D.3　有限表示代数の点と単項演算の実現

## Implementation notes

指定生成元を基底に取る構成6.4 の実現に対して、座標環の同型を通して
`chartPointEquiv` を使う。これにより解の組だけを取り出す方法では失われる
演算と基底を保ち、構成16.8 の読み出しを同じ実現上で計算できる。
-/

open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  {m q : ℕ} (P : Algebra.Presentation k A (Fin m) (Fin q))

/-- 定理D.3 で補題D.2 の有限表示が与える点と、指定生成元を基底とする
実現の対応。本文通り任意の `k` 代数 `R` を係数に取る。 -/
def realizationEquiv :
    (A →ₐ[k] R) ≃ NormalizedMarkedFreeRealization (R := R) k (chart m) (presentation P.relation) :=
  (AlgEquiv.arrowCongr (chartRingEquiv P).symm AlgEquiv.refl).trans
    (chartPointEquiv k (chart m) (presentation P.relation))

variable (f : A →ₐ[k] R)

/-- 定理D.3 の `R` 点に対応する実現は、構成6.4 で同じ点を座標環から読んだもの。 -/
theorem realizationEquiv_apply :
    realizationEquiv P f = chartPointEquiv k (chart m) (presentation P.relation)
      (f.comp (chartRingEquiv P).toAlgHom) := rfl

/-- 定理D.3 の対応は構成6.4 の係数変更と可換である。
二つの係数代数とその間の任意の `k` 代数射についての計算補題。 -/
theorem realizationEquiv_natural {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S) :
    realizationEquiv P (g.comp f) =
      normalizedMap k (chart m) (presentation P.relation) g (realizationEquiv P f) :=
  chartPointEquiv_natural k (chart m) (presentation P.relation) g
    (f.comp (chartRingEquiv P).toAlgHom)

/-- 定理D.3 の式 `uᵢ(e) = xᵢ e` で、有限表示の生成元を `R` 点で評価すると
対応する実現の演算係数が得られる。 -/
theorem scalar_realizationEquiv (i : Fin m) :
    scalar (realizationEquiv P f).val.realization (realizationEquiv P f).val.carrierBasis i =
      f (P.val i) := by
  let v := assignmentOfChartHom k (chart m) (presentation P.relation)
    (f.comp (chartRingEquiv P).toAlgHom)
  exact (scalar_assignment k v i).trans (congrArg f (chartRingEquiv_chartGenerator P i))

/-- 定理D.3 の多項式代表からの正則読み出し。本文の任意の多項式と `R` 点に対し、
構成16.8 の一次係数は有限表示での値の像に一致する。 -/
theorem termCoefficient_realizationEquiv (p : MvPolynomial (Fin m) k) :
    Scalar.termCoefficient (normalizedToAffine (presentation P.relation) (realizationEquiv P f))
        (realizationEquiv P f).val.carrierBasis (term p) 0 (Finsupp.single (coord m) 1) =
      f (aeval P.val p) := by
  change coeff (Finsupp.single (coord m) 1)
    ((term p).expand (algebraMap k R) (realizationEquiv P f).val.realization
      (realizationEquiv P f).val.carrierBasis 0) = _
  rw [expand_term, coeff_C_mul, coeff_X, mul_one, funext (scalar_realizationEquiv P f),
    comp_aeval_apply]

end SHIGURE.Diagnostic.Line
