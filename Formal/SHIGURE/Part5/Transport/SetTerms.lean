import Formal.SHIGURE.Part5.Transport.SetCongruence

/-!
# 構成14.6b　代入項の評価と忘却の操作

## Implementation notes

第1章の引き戻しは目標の Law が成立した後に使える。自由構造上で翻訳関係を作るには、
導出の健全性を使う前に、部分操作の空性により任意の項の値を計算する。
構造射による保存と引き戻しのグラフの特徴づけにより二つの読み方を結び付ける。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {σ : Signature.{u}} [IsEmpty σ.Partial]

/-- 全域の項の値は構造射によって保たれる。 -/
theorem totalValue_map {A B : Structure σ} (h : A ⟶ B)
    {Γ s} (p : Term σ Γ s) (x : Assignment A.carrier Γ) :
    h.onSort s (p.totalValue A x) = p.totalValue B (x.map h.onSort) :=
  Term.evaluates_unique B p _ (h.evaluates_map p x _ (Term.evaluates_totalValue A p x))
    (Term.evaluates_totalValue B p _)

variable {S T : Theory.{u}} [IsEmpty T.signature.Partial] (i : Interpretation S T)

/-- 翻訳された項を、Law を課す前の構造でも評価する。 -/
def translated (B : Structure T.signature) (f : Operation S.signature)
    (x : Assignment (fun s => B.carrier (i.onSort s)) f.arity.inputs) :
    B.carrier (i.onSort f.arity.output) :=
  (i.translation.operation f).totalValue B (x.mapSorts i.onSort)

/-- 翻訳された項の評価と構造射の交換。 -/
theorem translated_map {A B : Structure T.signature} (h : A ⟶ B) (f : Operation S.signature)
    (x : Assignment (fun s => A.carrier (i.onSort s)) f.arity.inputs) :
    h.onSort _ (translated i A f x) =
      translated i B f (x.map fun s => h.onSort (i.onSort s)) := by
  unfold translated
  rw [totalValue_map,Assignment.mapSorts_map]

/-- 目標モデルでは翻訳項の値が引き戻した全域操作の値に一致する。 -/
theorem translated_total (B : Model T) (f : S.signature.Total)
    (x : Assignment (i.pullbackModel B).obj.carrier (S.signature.totalArity f).inputs) :
    translated i B.obj (.total f) x = (i.pullbackModel B).obj.total f x :=
  ((i.pullbackModel B).obj.graph_total_iff f x _ |>.mp
    ((i.pullback_graph_iff B.obj B.property (.total f) x _).mpr
      (Term.evaluates_totalValue B.obj _ _))).symm

/-- 可変出力の量についても翻訳項の値が引き戻した量の値に一致する。 -/
theorem translated_quantity (B : Model T) (q : S.signature.Quantity)
    (x : Assignment (i.pullbackModel B).obj.carrier (S.signature.quantityArity q).inputs) :
    translated i B.obj (.quantity q) x = (i.pullbackModel B).obj.quantity q x :=
  ((i.pullbackModel B).obj.graph_quantity_iff q x _ |>.mp
    ((i.pullback_graph_iff B.obj B.property (.quantity q) x _).mpr
      (Term.evaluates_totalValue B.obj _ _))).symm

end SHIGURE.Transport.Equational
