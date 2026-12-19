import Formal.SHIGURE.Part5.Transport.ConstraintTensorModel
import Formal.SHIGURE.Part5.Transport.ConstraintRaw
import Formal.SHIGURE.Part5.Transport.ConstraintReading

/-!
# 構成14.10c　翻訳添字と全座標を保った多重線形条件の追加

## Implementation notes

元の有限個の追加条件に禁止係数の消滅を加える。宣言、理論射と翻訳間の名前の輸送は変更しない。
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
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals

namespace Tensor
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable (D : Input k)

/-- 既存の比較を保ち、構成14.10c のテンソル条件を追加した多項式表示。 -/
def input : Input k where
  Index := D.Index
  groupoid := D.groupoid
  spec i := spec (D.spec i)
  shape := D.shape
  same := D.same
  original := {
    theory := ⟨@D.original.theory.map,
      @D.original.theory.map_id,
      @D.original.theory.map_comp,
      @D.original.theory.square⟩
    rank_map := @D.original.rank_map
    sharedSource := ⟨@D.original.sharedSource.map,
      @D.original.sharedSource.map_id,
      @D.original.sharedSource.map_comp,
      @D.original.sharedSource.sort_map⟩
    sharedTarget := ⟨@D.original.sharedTarget.map,
      @D.original.sharedTarget.map_id,
      @D.original.sharedTarget.map_comp,
      @D.original.sharedTarget.sort_map⟩
    fixed := ⟨@D.original.fixed.map,
      @D.original.fixed.map_id,
      @D.original.fixed.map_comp,
      @D.original.fixed.sort_map⟩
    parameter := ⟨@D.original.parameter.map,
      @D.original.parameter.map_id,
      @D.original.parameter.map_comp,
      @D.original.parameter.sort_map⟩ }

/-- 多重線形条件を検査する前の同じ生記録。 -/
def wrap (x : Raw D R) : Raw (input D) R := ⟨x.index,packData x.data,x.inverse⟩

/-- 追加条件を課す前後の検査対象は同一。 -/
def rawEquiv (R : Type u) : Raw D R ≃ Raw (input D) R where
  toFun := wrap D
  invFun x := ⟨x.index,forgetData x.data,x.inverse⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 制約を検査する前の全データは元の係数変更に従う。 -/
theorem wrap_map (b : R →ₐ[k] S) (x : Raw D R) :
    wrap D (rawMap D b x) = rawMap (input D) b (wrap D x) := rfl

/-- 生記録の全許容条件は元の許容条件とテンソル条件の連言。 -/
theorem valid_iff (x : Raw D R) :
    valid (input D) (wrap D x) ↔ valid D x ∧ IsTensor x.data := by
  constructor
  · intro h
    let c := (normal (input D) R ⟨wrap D x,h⟩).2
    let z := forget (P := D.spec x.index) c
    exact ⟨((normal D R).symm ⟨x.index,z⟩).property,forget_isTensor c⟩
  · rintro ⟨h,l⟩
    exact ((normal (input D) R).symm ⟨x.index,pack (normal D R ⟨x,h⟩).2 l⟩).property


end Tensor
end SHIGURE.Transport.Constraint
