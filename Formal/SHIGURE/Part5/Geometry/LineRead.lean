import Formal.SHIGURE.Part5.Geometry.LineRealization
import Formal.SHIGURE.Part5.Geometry.ScalarRealization

/-!
# 定理D.3　原始読み出しと代表の選択独立性

## Implementation notes

表示から得た同じ一つの実現に対して、各元の多項式代表を単項の原始式にし、
構成16.8 の入力単項式の係数を読む。評価が代表によらないことは普遍点だけでなく
すべての係数代数上の実現で証明する。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q))

variable {R : Type u} [CommRing R] [Algebra k R] (f : A →ₐ[k] R)

/-- 定理D.3 の原始式の読み出し。第6章の正規化実現の名前付き基底を指定する。 -/
def expression (p : MvPolynomial (Fin m) k) :
    Scalar.AffineReading
      (normalizedToAffine (presentation P.relation) (realizationEquiv P f)) :=
  .coefficient (realizationEquiv P f).val.carrierBasis (term p) 0 (Finsupp.single (coord m) 1)

/-- 定理D.3 の任意の係数代数での読み出し。 -/
theorem expression_eval (p : MvPolynomial (Fin m) k) :
    (expression P f p).eval = f (aeval P.val p) :=
  termCoefficient_realizationEquiv P f p

/-- 定理D.3 の二つの多項式代表が同じ元を表す条件。 -/
theorem eq_iff_sub_mem (p t : MvPolynomial (Fin m) k) :
    aeval P.val p = aeval P.val t ↔ p - t ∈ Ideal.span (Set.range P.relation) := by
  rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub,
    sub_eq_zero]

/-- 定理D.3 の代表の選択独立性。関係式のイデアルに属する差は全実現で消える。 -/
theorem expression_eval_eq (p t : MvPolynomial (Fin m) k)
    (e : p - t ∈ Ideal.span (Set.range P.relation)) :
    (expression P f p).eval = (expression P f t).eval := by
  rw [expression_eval, expression_eval, (eq_iff_sub_mem P p t).mpr e]

/-- 定理D.3 の正則関数の値を、指定生成元を持つ同じ実現から読む。 -/
def readout (a : A) : A := (expression P (AlgHom.id k A) (P.σ a)).eval

/-- 定理D.3 の原始読み出しが指定の元を回収する。 -/
theorem readout_eq (a : A) : readout P a = a := by
  rw [readout, expression_eval, P.aeval_val_σ]
  rfl

/-- 定理D.3 の読み出しは点の係数変更で対応する式の評価に移る。 -/
theorem map_readout (a : A) : f (readout P a) = (expression P f (P.σ a)).eval := by
  rw [readout_eq, expression_eval, P.aeval_val_σ]

end SHIGURE.Diagnostic.Line
