import Formal.SHIGURE.Part5.Diagnostics.LocalRelation

/-!
# 定理16.6　適合空間への同型の特徴付け

## Implementation notes

同じ垂直サイクルでの評価だけで同型の値が決まることを示す。この一意性により、後続で代表の選択に関係なく連結射を計算できる。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の同型は垂直サイクルを退化部分に含めて評価する。 -/
theorem relationEquiv_class (z : LinearMap.ker (l₂ m).dualMap) (v : LinearMap.ker (A m)) :
    pairingW m hm (relationEquiv m hm (classOf (Q m hm) 1 z)).val (θ m hm (vClass m hm v)) =
      z.val (v.val,0) := by
  rw [relationEquiv_apply]
  have e : fromW m hm (θ m hm (vClass m hm v)) =
      (equivL m hm).symm (lClass m hm (cycleL m v)) :=
    (equivL m hm).eq_symm_apply.mpr ((fromW_θ m hm _).trans (j_vClass m hm v))
  rw [e]
  exact dualL_class m hm z (cycleL m v)

/-- 定理16.6 の適合空間の二元は全垂直サイクルでの評価で区別できる。 -/
theorem R_ext {r s : R m hm}
    (e : ∀ v : LinearMap.ker (A m), pairingW m hm r.val (θ m hm (vClass m hm v)) =
      pairingW m hm s.val (θ m hm (vClass m hm v))) : r = s := by
  apply Subtype.ext
  apply (pairingW m hm).injective
  apply LinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (θ m hm).surjective w
  obtain ⟨v,rfl⟩ := cls_surjective (V m) (A m) (vertical_zero m hm) u
  exact e v

/-- 定理16.6 の代表の判定。退化部分で閉じた汎関数の垂直成分だけで適合空間の元が決まる。 -/
theorem relationEquiv_iff (z : LinearMap.ker (l₂ m).dualMap) (r : R m hm) :
    relationEquiv m hm (classOf (Q m hm) 1 z) = r ↔
      ∀ v : LinearMap.ker (A m), pairingW m hm r.val (θ m hm (vClass m hm v)) = z.val (v.val,0) := by
  constructor
  · rintro rfl
    exact relationEquiv_class m hm z
  · intro h
    exact R_ext m hm fun v => (relationEquiv_class m hm z v).trans (h v).symm

end SHIGURE.Diagnostic.Image
