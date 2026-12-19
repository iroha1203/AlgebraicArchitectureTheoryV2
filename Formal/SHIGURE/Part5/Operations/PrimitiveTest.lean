import Formal.SHIGURE.Part5.Operations.PrimitiveRead
import Formal.SHIGURE.Part5.Diagnostics.Triangle
import Mathlib.Logic.Relation

/-!
# 構成16.12　関係完全性の検査

## Implementation notes

例16.14 と同じく二つの原始操作に同じラベルを与え、関係だけを変える。保存条件については値を分離した場合とも比較する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation

/-- 例16.14 の二つの原始操作を同じ値で読むデータ。 -/
def equalData : ReadingData Bool Unit (fun _ => ℤ) where
  Expr _ := Unit
  expr _ := ()
  eval _ _ _ := 0

/-- 例16.14 の二操作を区別する検査用の評価。 -/
def splitData : ReadingData Bool Unit (fun _ => Bool) where
  Expr _ := Unit
  expr _ := ()
  eval _ _ x := x

/-- 例16.14 の同じ値の二操作をすべて結べばラベルを保つ。 -/
theorem all_preserves : Preserves equalData (fun _ _ => True) :=
  fun _ _ _ => rfl

/-- 例16.14 と異なり値を区別すると、全関係はラベルを保たない。 -/
theorem all_not_preserves : ¬ Preserves splitData (fun _ _ => True) := by
  intro h
  have e : false = true := congrArg (fun a : Label splitData.value => a.2.val)
    (h ((),false) ((),true) trivial)
  cases e

/-- 例16.14 の入力で全関係を使えば関係完全性が成り立つ。 -/
theorem all_complete : Complete equalData (fun _ _ => True) :=
  fun _ _ _ => Relation.EqvGen.rel _ _ trivial

/-- 例16.14 の空関係は二操作を結ばない。 -/
theorem empty_not_complete : ¬ Complete equalData (fun _ _ => False) := by
  intro h
  have e := Quot.eqvGen_sound (h ((),false) ((),true) rfl)
  have he : false = true := congrArg
    (Quot.lift Prod.snd (fun _ _ h' => False.elim h')) e
  cases he

/-- 例16.14 の空関係でもラベルを保つので診断には読める。 -/
theorem empty_preserves : Preserves equalData (fun _ _ => False) :=
  fun _ _ h => h.elim

/-- 例16.14 の下流の入力。実際の差の読取値が全ラベルで消える。 -/
theorem difference_invisible :
    readout equalData _ empty_preserves
      (step _ ((),false) - step _ ((),true)) = 0 := by
  ext a
  rw [map_sub, Pi.sub_apply, readout_step, readout_step]
  exact sub_self _

/-- 例16.14 の一操作の実モデルでは生成元の整数座標は 1。 -/
theorem triangle_step :
    readout Triangle.data (fun _ _ => False) (fun _ _ h => h.elim)
      (step _ ((),())) (label Triangle.data ((),())) = 1 := by
  rw [readout_step, if_pos rfl]

/-- 例16.14 の実際の差は局所状態を変える。 -/
theorem difference_moves (x : Moves (fun (_ _ : Unit × Bool) => False)) :
    x + (step _ ((),false) - step _ ((),true)) ≠ x := by
  intro h
  have e := sub_eq_zero.mp (add_left_cancel (h.trans (add_zero x).symm))
  have h' := congrArg (extend (fun (_ _ : Unit × Bool) => False)
    (fun p => if p.2 then (0 : ℤ) else 1) (fun _ _ h₀ => h₀.elim)) e
  rw [extend_step,extend_step] at h'
  exact one_ne_zero h'

end SHIGURE.Diagnostic.Operation
