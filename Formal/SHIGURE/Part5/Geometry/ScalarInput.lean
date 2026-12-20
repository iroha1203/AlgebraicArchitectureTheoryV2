import Formal.SHIGURE.Part5.Diagnostics.LawFamily

/-!
# 定理16.9　評価値から再生成する診断入力

## Implementation notes

値の分割は式ごとに作る。全式の値の組で Source を先に割ると支持を移す手続きが必要になるため、
全射には恒等写像を使い、定義16.1 のラベルの段階で重複を除く。
-/

noncomputable section
universe u v z
namespace SHIGURE.Diagnostic.Scalar

variable {S L : Type u} {W : Type v} {K : Cells.{z}} (a : L → S → W)

/-- 構成16.8 の式を幾何点で評価した関数族を、指定された式として読む。 -/
def data : ReadingData S L (fun _ => W) where
  Expr _ := S → W
  expr := a
  eval _ f := f

/-- 定理16.9 の実現値は与えた関数で計算する。 -/
theorem data_value (l : L) : (data a).value l = a l := rfl

variable [Finite S] [Finite L] (U : Support K S) (h : U.FaceMono)

/-- 定理16.9 の評価後の診断入力。有限性と支持の包含は構成16.8 の仮定。 -/
def input : Input (data a) K S where
  q := id
  surj := Function.surjective_id
  sufficient _ _ _ e := congrArg _ e
  support := U
  mono := h

/-- 定理16.9 の可視性。値を実現する Source が支持に含まれることと同値。 -/
theorem seen_iff (l : L) (w : Set.range (a l)) (C : Set S) :
    (∃ s ∈ C, s ∈ labelSet (data a).value (input a U h).q (input a U h).surj ⟨l,w⟩) ↔
      ∃ s ∈ C, a l s = w.val :=
  (input a U h).visible_iff ⟨l,w⟩ C

end SHIGURE.Diagnostic.Scalar
