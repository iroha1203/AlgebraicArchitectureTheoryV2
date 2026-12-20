import Formal.SHIGURE.Part5.Geometry.LineCoordinate

/-!
# 定理D.3　演算合成による変数倍

## Implementation notes

多項式環での展開を用いると有限体でも多項式の係数が回収できる。
一引数かつ階数一なので、演算の構造定数の総和も入力変数の積も一つの項になる。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {m : ℕ} {k R : Type u}

/-- 定理D.3 の単項演算の入力位置。 -/
private instance oneInput : Unique (TensorPosition ([PUnit.unit] : List PUnit.{u+1})) where
  default := ⟨PUnit.unit, .here⟩
  uniq i := by
    rcases i with ⟨⟨⟩, _ | h⟩
    · rfl
    · exact nomatch h

variable [CommRing k] [CommRing R] (c : k →+* R)
  (M : TensorStructure R (signature m)) (b : ∀ s, Module.Basis (Fin (rank m s)) R (M.carrier s))

/-- 定理D.3 の単項演算による原始式の変数倍。任意の実現と基底で成り立つ。 -/
theorem expand_act (i : Fin m) (t : Term k m) :
    (act i t).expand c M b 0 = C (scalar M b i) * t.expand c M b 0 := by
  letI : Unique (TensorPosition ((signature.{u} m).totalArity (ULift.up i)).inputs) := oneInput
  simp only [act, PolynomialTerm.expand, operationPolynomial, Fintype.sum_unique,
    Fintype.prod_unique]
  rfl

end SHIGURE.Diagnostic.Line
