import Formal.SHIGURE.Part5.Spectral.Unary

/-!
# 構成D.7・16.31　係数変更と原始線形式の評価

## Implementation notes

第6章の切断の制限、実現の射、引き戻しの単位に共通する半線形性を使う。
同じ環上の `TensorStructure.Hom` だけでは係数環が変わる制限を扱えないため、
各 sort の写像と原始操作を保つ等式を直接受け取る。係数の等式は
`sectionBaseMap_restrict` や `sectionBaseMap_appLE` から各元で読み取れる。
可変位置以外は閉項の評価を運ぶ。変数のない入力族は外延性で一意に決まる。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked

universe u
namespace SHIGURE

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {sig : Signature.{u}}
    (c : k →+* R) (c' : k →+* S) (φ : R →+* S)
    (A : TensorStructure R sig) (B : TensorStructure S sig)
    (h : ∀ s, A.carrier s → B.carrier s)
    (hc : ∀ r, φ (c r) = c' r)
    (hzero : ∀ s, h s 0 = 0)
    (hadd : ∀ s x y, h s (x + y) = h s x + h s y)
    (hsmul : ∀ s (r : R) x, h s (r • x) = φ r • h s x)
    (hop : ∀ (e : PrimitiveSymbol sig) (x : ∀ j : TensorPosition (primitiveArity e).inputs,
        A.carrier j.1), h _ (primitiveOperation R A e x) =
      primitiveOperation S B e (fun j => h j.1 (x j)))

include hc hzero hadd hsmul hop

namespace RealizationFamilies.PolynomialTerm

/-- 構成D.7 の固定引数に使う定義6.1 の項の評価の API 補題。
係数の可換性、各 sort の半線形性、原始操作の保存から、入力族を写したときの値を求める。 -/
theorem eval_semilinear {Γ : List sig.SortType} (x : ∀ i : TensorPosition Γ, A.carrier i.1)
    {s} (t : PolynomialTerm k sig Γ s) :
    h s (t.eval c A x) = t.eval c' B (fun i => h i.1 (x i)) := by
  induction t with
  | var i => rfl
  | total f args ih =>
    exact (hop (.inl f) (fun i => (args i).eval c A x)).trans
      (congrArg (B.total f) (funext ih))
  | quantity q args ih =>
    exact (hop (.inr q) (fun i => (args i).eval c A x)).trans
      (congrArg (B.quantity q) (funext ih))
  | zero s => exact hzero s
  | add p q hp hq => rw [eval, hadd, hp, hq, eval]
  | smul r p hp => rw [eval, hsmul, hc, hp, eval]

end RealizationFamilies.PolynomialTerm

namespace Diagnostic.Spectral

/-- 構成D.7 の `fixedArgs` の API 補題。第6章の原始操作を保つ半線形写像で、
指定位置以外に代入した閉項を係数変更後の同じ閉項に移す。 -/
theorem fixedArgs_semilinear_of_ne (e : PrimitiveSymbol sig)
    (i : TensorPosition (primitiveArity e).inputs)
    (args : ∀ j : TensorPosition (primitiveArity e).inputs, j ≠ i → PolynomialTerm k sig [] j.1)
    (j : TensorPosition (primitiveArity e).inputs) (hj : j ≠ i) :
    h j.1 (fixedArgs c A e i args j) = fixedArgs c' B e i args j := by
  rw [fixedArgs_of_ne c A e i args j hj, fixedArgs_of_ne c' B e i args j hj,
    PolynomialTerm.eval_semilinear c c' φ A B h hc hzero hadd hsmul hop]
  apply congrArg (fun y => (args j hj).eval c' B y)
  funext z
  cases z with
  | mk _ v => cases v

/-- 構成D.7・16.31 の `Unary.eval` の API 補題。第6章の係数と両種の原始操作に
両立する半線形写像は、同じ式で生成した単項線形写像と可換する。 -/
theorem Unary.eval_semilinear {a b} (t : Unary k sig a b) (x : A.carrier a) :
    h b (t.eval c A x) = t.eval c' B (h a x) := by
  classical
  induction t with
  | slot e i args =>
    rw [eval_slot, hop, eval_slot]
    apply congrArg (primitiveOperation S B e)
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact fixedArgs_semilinear_of_ne c c' φ A B h hc hzero hadd hsmul hop e i args j hj
  | comp p q hp hq =>
    rw [eval_comp, eval_comp, LinearMap.comp_apply, LinearMap.comp_apply, hq, hp]
  | add p q hp hq =>
    rw [eval_add, eval_add, LinearMap.add_apply, LinearMap.add_apply, hadd, hp, hq]
  | smul r p hp =>
    rw [eval_smul, eval_smul, LinearMap.smul_apply, LinearMap.smul_apply, hsmul, hc, hp]

end Diagnostic.Spectral
end SHIGURE
