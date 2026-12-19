import Formal.SHIGURE.Part5.Transport.CompletePrimitive
import Formal.SHIGURE.Part5.Transport.CompleteEvaluation

/-!
# 系14.10a　評価の各節を記録と同じ原始対応で運ぶ

## Implementation notes

演算の入力型にも記録に使った型の式を指定する。式が同じ出力型を持っても、
担体の値と観測値では対応する座標が異なりうるため、出力だけを一括で
指定する方法では各読み取りでの対応を復元できない。
-/

open CategoryTheory
universe u w z k v i
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Evaluation

variable {I : Type i} {X Y : I → Type v}
    {C : Type u} [Category.{w} C] {D : Type z} [Category.{k} D] {E : Type v}

/-- 各演算の入力を共通の原始型の族で表す。最終出力の型は別に指定する。 -/
def TypedLayout (e : ∀ a, X a ≃ Y a) :
    {E : Type v} → Formula C E → Type (max i (v+1))
  | _, .leaf _ => PUnit
  | _, .node (A := A) _ args => ∀ j, RecordType e (A j) × TypedLayout e (args j)

variable {e : ∀ a, X a ≃ Y a}

/-- 系14.10a の各節の値の対応を、型の式から既存の評価輸送へ渡す。 -/
def layout : {E : Type v} → (t : Formula C E) → TypedLayout e t → Layout.{u,w,v,v} t
  | _, .leaf _, _ => PUnit.unit
  | _, .node _ args, l => fun j =>
      ⟨(l j).1.target, (l j).1.change, layout (args j) (l j).2⟩

/-- 有限演算での輸送は型の式から作った入力の積と出力による共役。 -/
theorem move_typed_node (G : C ≌ D) (d : RecordType e E)
    {n : ℕ} {A : Fin n → Type v} (op : ((j : Fin n) → A j) → E)
    (a : ∀ j, Formula C (A j)) (l : ∀ j, RecordType e (A j) × TypedLayout e (a j)) :
    move G (.node op a) (layout (e := e) (.node op a) l) d.change =
      Formula.node (A := fun j => (l j).1.target)
        (Equiv.arrowCongr (Equiv.piCongrRight fun j => (l j).1.change) d.change op)
        (fun j => move G (a j) (layout (e := e) (a j) (l j).2) (l j).1.change) := rfl

end SHIGURE.Transport.Solution.Complete.Evaluation
