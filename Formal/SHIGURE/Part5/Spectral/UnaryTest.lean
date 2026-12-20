import Formal.SHIGURE.Part5.Spectral.Unary
import Formal.SHIGURE.Part2.Quotient.RankOneEquationExamples

/-!
# 構成D.7・16.31　階数一の実現における評価

## Implementation notes

第6章の二乗零の表示にある原始操作を取り、指定した一つの可変位置で
評価して元の自己準同型と比較する。零と単位を同じ階数一の自由担体で試し、
合成から原始 Law の条件が得られることを確かめる。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open SHIGURE.RealizationFamilies.Quotient.Examples
variable {k R : Type u} [CommRing k] [CommRing R] (c : k →+* R)

/-- 構成D.7 の単項式の例。唯一の入力位置を変数に選ぶ。 -/
def single (k : Type u) : Unary k squareZeroSignature.{u} PUnit.unit PUnit.unit :=
  .slot (Sum.inl PUnit.unit : PrimitiveSymbol squareZeroSignature.{u})
    ⟨PUnit.unit, .here⟩ fun j _ => .zero j.1

/-- 構成D.7 の評価は第6章の実際の単項自己準同型である。 -/
theorem eval_single (A : TensorStructure R squareZeroSignature.{u}) :
    (single k).eval c A = unaryLinear A := by
  classical
  apply LinearMap.ext
  intro v
  let e := (Sum.inl PUnit.unit : PrimitiveSymbol squareZeroSignature.{u})
  let i : TensorPosition (primitiveArity e).inputs := ⟨PUnit.unit, .here⟩
  let x := Function.update (fixedArgs c A e i (fun j _ => .zero j.1)) i v
  have hx : x i = v := Function.update_self _ _ _
  exact (unaryLinear_apply A x).symm.trans (congrArg (unaryLinear A) hx)

/-- 構成16.31 の二段の合成で、同じ第6章の Law を判定できる。 -/
theorem eval_square_iff (A : TensorStructure R squareZeroSignature.{u}) :
    ((single k).comp (single k)).eval c A = 0 ↔
      ((squareZeroLaws k).polynomialLaw PUnit.unit).Holds c A := by
  rw [Unary.eval_comp, eval_single, squareZero_polynomialLaw_iff]

/-- 構成16.31 の同じ階数一の自由実現で、係数 0 では二乗零、1 では二乗零でない。 -/
theorem square_test (k : Type u) [CommRing k] [Nontrivial k] :
    let p := (single k).comp (single k)
    let A := fun z : k => freeStructure (sig := squareZeroSignature.{u}) (fun _ => 1) k (fun _ => z)
    p.eval (RingHom.id k) (A 0) = 0 ∧ p.eval (RingHom.id k) (A 1) ≠ 0 := by
  simp [ne_eq, eval_square_iff, squareZero_freeRankOne_iff]

end SHIGURE.Diagnostic.Spectral
