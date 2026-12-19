import Formal.SHIGURE.Part5.Transport.ConstraintEntries

/-!
# 構成14.10c　許容性に先立つ生記録

## Implementation notes

定義8.1 の出力には残差の消滅を要求しない。第8章で組立済みの出力に用いた
Record は、この型に独立に許容条件を課したものと照合する。
単元の逆元の欄も独立に取り、候補を作る時点で初めて積の条件を使う。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)
open MvPolynomial

/-- 翻訳添字と未検査の全座標。固定同定の両方向は辺の行列に入る。 -/
structure Raw (D : Input k) (R : Type u) where
  /-- 語翻訳を指定する添字。 -/
  index : D.Index
  /-- 次数範囲の全係数、状態行列とパラメータ。 -/
  data : (D.spec index).RawData R
  /-- 単元条件ごとの逆元の候補。 -/
  inverse : (D.spec index).UnitName → R

/-- 定義8.1 の出力型に対する独立な判定。条件は定義8.5 の全残差である。 -/
def valid (x : Raw D R) : Prop :=
  let P := D.spec x.index
  (∀ v l j ν, coeff ν ((P.equation v l).residual (x.data.vertex v) j) = 0) ∧
  (∀ e f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
    (x.data.vertex e.1) (x.data.vertex e.2.1) (x.data.matrices e) f j) = 0) ∧
  (∀ e q j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
    (x.data.vertex e.1) (x.data.vertex e.2.1) (x.data.matrices e) q j) = 0) ∧
  (∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e) (x.data.matrices e)) ∧
  (∀ r s i j, diagramPathMatrix P x.data.matrices (P.shape.left r) s i j =
    diagramPathMatrix P x.data.matrices (P.shape.right r) s
      (Fin.cast (congrArg (P.rank (P.shape.target r))
        (congrFun (P.relationTyping r).onSort_eq s)) i) j) ∧
  (∀ f, FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
    (x.data.vertex (P.fixedVertex f)) ((P.fixedData f).baseChange (algebraMap k R))) ∧
  (∀ i, aeval x.data.coordinates (P.extraEquation i) = 0) ∧
  ∀ i, x.inverse i * aeval x.data.coordinates (P.unitValue i) = 1

/-- 許容部分と組立済みの正規形の対応。逆元の欄を含め、双方で全成分を回復する。 -/
def normal (R : Type u) [CommRing R] [Algebra k R] :
    {x : Raw D R // valid D x} ≃ Record D R where
  toFun x :=
    let h := x.property
    (⟨x.val.index,⟨x.val.data,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,x.val.inverse,h.2.2.2.2.2.2.2⟩⟩ :
      IndexedDiagramCandidate D.spec R)
  invFun x :=
    let c : IndexedDiagramCandidate D.spec R := x
    ⟨⟨c.1,c.2.data,c.2.unitInverse⟩,c.2.laws,c.2.total,c.2.quantity,c.2.shared,c.2.relations,
      c.2.fixed,c.2.equations,c.2.unitEquation⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 任意の生記録を、許容条件の成否によらず成分ごとに移す。 -/
def rawMap (b : R →ₐ[k] S) (x : Raw D R) : Raw D S :=
  ⟨x.index,x.data.mapCoefficients b,b ∘ x.inverse⟩

/-- 正規形上の作用は全生記録の成分作用を制限したもの。 -/
theorem normal_change (b : R →ₐ[k] S) (c : Record D R) :
    ((normal D S).symm ((change D b).onData none c)).val =
      rawMap D b ((normal D R).symm c).val := rfl

/-- 生記録の全残差が消えていれば、その像でも全ての条件が成り立つ。 -/
theorem valid_map (b : R →ₐ[k] S) {x : Raw D R} (h : valid D x) :
    valid D (rawMap D b x) := by
  let c := normal D R ⟨x,h⟩
  have he : ((normal D R).symm c).val = x :=
    congrArg Subtype.val ((normal D R).symm_apply_apply ⟨x,h⟩)
  have eq := normal_change D b c
  rw [he] at eq
  rw [← eq]
  exact ((normal D S).symm _).property

end SHIGURE.Transport.Constraint
