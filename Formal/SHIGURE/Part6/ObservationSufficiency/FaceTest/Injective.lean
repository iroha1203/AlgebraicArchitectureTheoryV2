import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Stage
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Representatives

/-!
# 20.6 節　一次比較の単射性の判定条件

## Implementation notes

細側で完全元になる閉元に対し、その原像の負と閉元自身を並べると
連立方程式の核が得られる。逆向きには核の右成分の類が零になることを
比較の単射性で示す。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k] {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 20.6 節の面を含む場合。比較が単射であることは核の右成分の検査と同値。 -/
theorem injective_iff : Function.Injective (comparison k m hm) ↔ Reflects k m := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h t ht
    obtain ⟨ha, hx⟩ := (system_zero k m t).mp ht
    let x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom :=
      ⟨right k K.V M.E t, (closed_iff k M _).mpr hx⟩
    apply (class_zero k M x).mp
    apply h
    apply (image_zero k m hm x).mpr
    refine ⟨-left k K.V M.E t, ?_⟩
    rw [map_neg]
    exact (neg_eq_iff_add_eq_zero).mpr ha
  · intro h y hy
    obtain ⟨x, rfl⟩ := classOf_surjective (M.cochains k) 1 y
    obtain ⟨a, ha⟩ := (image_zero k m hm x).mp hy
    apply (class_zero k M x).mpr
    apply h (Sum.elim (-a) x.val)
    apply (system_zero k m _).mpr
    refine ⟨?_, (closed_iff k M _).mp x.property⟩
    change d₀ k K (-a) + pull k m x.val = 0
    rw [map_neg, ha, neg_add_cancel]

end SHIGURE.LawSupport.FaceTest
