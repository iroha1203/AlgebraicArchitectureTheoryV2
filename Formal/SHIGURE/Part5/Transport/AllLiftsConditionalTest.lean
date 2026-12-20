import Formal.SHIGURE.Part5.Transport.AllLiftsConditional
import Formal.SHIGURE.Part5.Transport.AllLiftsExample

/-!
# 第15章 §15.5　二点の非可逆変更への固定・評価条件

## Implementation notes

固定する図式には変更そのものの始域と終域を含め、同定のデータを取り出せるようにする。
正規化後の恒等射の可逆性で判定すると元の非可逆性を見失うので、評価条件を加えた後も
元の射を射影で読み出す。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Lifting.Two
open Normalization

/-- §15.5 の二点例。持ち上げた変更を一つの矢印からなる固定図式として読む。 -/
def arrowRecord : AllLifts (Marked.normalize (Type))
    (Arrow.mk (𝟙 ((Marked.normalize (Type)).obj comparison))) ⥤
      (Discrete Unit ⥤ Arrow (Marked.Comparison (Type))) :=
  CategoryTheory.Limits.CategoricalPullback.π₁ _ _ ⋙ Core.inclusion _ ⋙
    Functor.const (Discrete Unit)

/-- §15.5 の非可逆な持ち上げに対し、その変更を固定し定数 false の読みを
許すと元の変更は非可逆のまま残る。同じ値を除外すると解は存在しない。 -/
theorem conditional_collapse :
    let d := arrowRecord.obj object
    let t : Solution.Formula (EndpointFiber arrowRecord d) Bool :=
      .leaf ((Functor.const _).obj (Discrete.mk false))
    (∃ r : Solution.Fiber t {false}, r.fst.fst = object ∧ ¬ IsIso r.fst.fst.fst.of.hom) ∧
      IsEmpty (Solution.Fiber t {true}) := by
  intro d t
  have h : t.eval (endpointFiberObj arrowRecord d object (Iso.refl _)) ∈ ({false} : Set Bool) :=
    rfl
  refine ⟨⟨conditionalLift arrowRecord d t {false} object (Iso.refl _) h, rfl, ?_⟩, ⟨?_⟩⟩
  · exact mt (conditionalLift_isIso_iff arrowRecord d t {false} object (Iso.refl _) h).mp
      object_not_iso
  · intro r
    have eq := conditionalLift_value arrowRecord d t {true} r
    exact Bool.false_ne_true (eq.trans r.snd.as.property)

end SHIGURE.Transport.Lifting.Two
