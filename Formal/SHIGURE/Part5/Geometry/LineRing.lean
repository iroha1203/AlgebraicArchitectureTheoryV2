import Formal.SHIGURE.Part5.Geometry.LineIdeal
import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# 定理D.3　単項演算のチャートの座標環

## Implementation notes

構成6.4 の変数を `variableEquiv` で有限表示の変数と対応させる。
`chartLawIdeal_eq_span` で関係式の添字は既に `Fin q` に戻っているので、
mathlib の `Algebra.Presentation.reindex` では変数だけを付け替える。
体上の点での一致だけでは冪零元の情報が失われるため、イデアルの等式から
商環の同型を作り、生成元の像を特定する。
-/

open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q))

/-- 定理D.3 の座標環の同定。補題D.2 から引き継ぐ可換環 `k` と有限表示 `P` から
構成6.4 の Law の商環を元の `k` 代数に移す。 -/
def chartRingEquiv :
    ChartRing (rank m) (chart m) (presentation P.relation) ≃ₐ[k] A :=
  let Q := P.reindex (variableEquiv.{u} m) (Equiv.refl (Fin q))
  let h := (chartLawIdeal_eq_span P.relation).trans Q.span_range_relation_eq_ker
  (Ideal.quotientEquivAlgOfEq k h).trans (Q.quotientEquiv.restrictScalars k)

/-- 定理D.3 の有限表示に対する `chartRingEquiv` の計算補題。
チャート多項式の剰余類は、表示の指定する元での評価に移る。 -/
theorem chartRingEquiv_chartQuotient (p : ChartAmbient k (chart m)) :
    chartRingEquiv P (chartQuotient (rank m) (chart m) (presentation P.relation) p) =
      aeval (P.val ∘ variableEquiv m) p := rfl

/-- 定理D.3 の `uᵢ(e) = xᵢ e` の係数を有限表示の生成元と同定する
`chartRingEquiv` の計算補題。添字は本文の単項演算の一つを指定する。 -/
theorem chartRingEquiv_chartGenerator (i : Fin m) :
    chartRingEquiv P
      (chartGenerator (rank m) (chart m) (presentation P.relation) (variableOf i)) =
        P.val i := by
  rw [chartGenerator, chartRingEquiv_chartQuotient]
  exact aeval_X (P.val ∘ variableEquiv.{u} m) (variableOf i)

end SHIGURE.Diagnostic.Line
