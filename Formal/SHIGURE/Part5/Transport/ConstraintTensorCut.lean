import Formal.SHIGURE.Part5.Transport.ConstraintTensorForget
import Formal.SHIGURE.Part5.Transport.RestrictionRaw

/-!
# 構成14.10c　有限自由テンソル記録の宣言制限

## Implementation notes

元の多項式表示で宣言を選び、残る操作・量の単項式を第8章の座標対応で読み戻す。
テンソル条件を先に追加してその全方程式の支持を要求すると、削除した操作の禁止係数も
残す必要が生じる。ここでは残った各入力位置で指数の和を直接比較する。
-/

open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals SHIGURE.DeclarationContext

universe u
namespace SHIGURE.Transport.Constraint.Tensor

/-- 構成14.10c の `OnePerInput` 用補題。宣言の入力リストの等式に沿って単項式を
元に戻すとき、同じ sort の別の位置を区別したまま各位置の次数を読み取れる。 -/
private theorem onePerInput_of_restriction {S T : Signature.{u}}
    (sorts : S.SortType → T.SortType) (rank : T.SortType → ℕ)
    (Γ : List S.SortType) {Δ : List T.SortType} (e : Γ.map sorts = Δ)
    {d : ℕ} (ν : BoundedMonomial (InputCoordinate (rank ∘ sorts) Γ) d)
    (h : OnePerInput (supportedMonomialEquiv
      (restrictionArityInputEquiv sorts rank Γ e) d ν).val) :
    OnePerInput ν.val := by
  cases e
  rintro ⟨s, i⟩
  refine Eq.trans ?_ (h ⟨sorts s, i.mapSorts sorts⟩)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg ν.val (restrictionInputEquiv_symm_apply (rank := rank) sorts Γ s i j)).symm

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}

/-- 構成14.10c の生の係数配列に対する補題。定義8.5 の宣言制限と元のテンソル条件から、
残った操作・量の禁止係数が消える。元の配列への他の許容条件は不要である。 -/
theorem rawCut_tensor (A : Restriction.Selection P) {x : P.RawData R} (h : IsTensor x) :
    IsTensor (Restriction.rawCut A x) := by
  intro v i hi
  refine (congrFun (selectedRawData_coordinates P A.names A.trees A.closed A.sorts
    A.totals A.quantities A.extra A.units x) (.inl ⟨v, i⟩)).trans ?_
  let n := Selected.names (A.names v)
  rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
  · refine h v (.inl ⟨n.onTotal f, j, supportedMonomialEquiv
      (totalRestrictionInputEquiv n (P.rank v) f) ((P.degree v).total (n.onTotal f)) ν⟩)
      (fun hf => hi ?_)
    exact onePerInput_of_restriction n.onSort (P.rank v) _
      (congrArg Arity.inputs (n.totalArity f)) ν hf
  · refine h v (.inr ⟨n.onQuantity q, j, supportedMonomialEquiv
      (quantityRestrictionInputEquiv n (P.rank v) q) ((P.degree v).quantity (n.onQuantity q)) ν⟩)
      (fun hq => hi ?_)
    exact onePerInput_of_restriction n.onSort (P.rank v) _
      (congrArg Arity.inputs (n.quantityArity q)) ν hq

/-- 構成14.10c の有限自由テンソル記録に対する宣言制限。設定14.9 の制限関手は
元の多項式記録で許される任意の宣言選択について多重線形性を保つ。 -/
theorem select_tensor [Algebra k R] {D : Input k} (C : Restriction.Plan D)
    {x : Record D R} (h : IsTensor x.2.data) :
    IsTensor ((Restriction.select C R).obj x).2.data := by
  rw [Restriction.select_obj]
  change IsTensor (Restriction.cut (C.atIndex x.1) x.2).data
  rw [Restriction.cut_data]
  exact rawCut_tensor (C.atIndex x.1) h

end SHIGURE.Transport.Constraint.Tensor
