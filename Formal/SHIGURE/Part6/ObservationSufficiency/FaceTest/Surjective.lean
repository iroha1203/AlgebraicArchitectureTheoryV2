import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Stage
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Representatives

/-!
# 20.6 節　一次比較の全射性の判定条件

## Implementation notes

細側の任意の閉元が、粗側の閉元の引き戻しに完全元を加えたものであることを
調べる。粗側の閉性を連立方程式の第二成分に入れることで、面を忘れた場合に
余分な持ち上げを数えることを防ぐ。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k] {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 20.6 節の面を含む場合。比較が全射であることは閉元の持ち上げ検査と同値。 -/
theorem surjective_iff : Function.Surjective (comparison k m hm) ↔ Reaches k m := by
  constructor
  · intro h z hz
    let y : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom :=
      ⟨z, (closed_iff k K _).mpr hz⟩
    obtain ⟨b, hb⟩ := h (classOf (K.cochains k) 1 y)
    obtain ⟨x, rfl⟩ := classOf_surjective (M.cochains k) 1 b
    obtain ⟨a, ha⟩ := (image_eq k m hm x y).mp hb
    exact ⟨Sum.elim a x.val, (system_eq k m _ _).mpr
      ⟨ha, (closed_iff k M _).mp x.property⟩⟩
  · intro h y
    obtain ⟨z, rfl⟩ := classOf_surjective (K.cochains k) 1 y
    obtain ⟨t, ht⟩ := h _ ((closed_iff k K _).mp z.property)
    obtain ⟨ha, hx⟩ := (system_eq k m _ _).mp ht
    let x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom :=
      ⟨right k K.V M.E t, (closed_iff k M _).mpr hx⟩
    exact ⟨classOf (M.cochains k) 1 x, (image_eq k m hm x z).mpr ⟨_, ha⟩⟩

end SHIGURE.LawSupport.FaceTest
