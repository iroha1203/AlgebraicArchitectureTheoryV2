import Formal.SHIGURE.Part5.Numbering.SwapExact
import Mathlib.Data.ZMod.Basic

/-!
# 例D.10　二元体係数で不変部分を取ると全射性が失われる例

## Implementation notes

本文の診断係数だけを `ZMod 2` に固定し、二根上の関数には `exchange` を使う。
積型への座標変換を挟むと作用の移送が必要になるため、二つの評価写像を加える。
像は `Submodule.map` で計算し、終域の自明作用の固定部分への全射性を
`Set.SurjOn` と制限写像の両方で検査する。幾何の係数体の標数は使わない。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

/-- 例D.10 の主張。本文の二元体係数では符号が消え、対角部分が反対称部分と一致する。 -/
theorem fixed_eq_anti_two :
    fixed (exchange (ZMod 2)) = anti (exchange (ZMod 2)) := by
  ext x
  rw [mem_fixed, mem_anti, ZModModule.neg_eq_self]

/-- 例D.10 で指定された交換加群から自明作用の二元体への和写像。 -/
def sumTwo : (Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  let ev := LinearMap.proj (R := ZMod 2) (φ := fun _ : Bool => ZMod 2)
  ev false + ev true

/-- 例D.10 の `sumTwo` の計算補題。本文の二根の番号を `false`, `true` とする。 -/
theorem sumTwo_apply (x : Bool → ZMod 2) : sumTwo x = x false + x true := rfl

/-- 例D.10 の `sumTwo` の同変性。本文通り終域の作用は恒等写像とする。 -/
theorem sumTwo_equivariant :
    Function.Semiconj sumTwo (exchange (ZMod 2))
      (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) := by
  intro x
  exact add_comm (x true) (x false)

/-- 例D.10 の和写像の全射性。二元体の任意の元を第一座標に置いて持ち上げる。 -/
theorem sumTwo_surjective : Function.Surjective sumTwo := by
  intro a
  exact ⟨fun b => if b then 0 else a, add_zero a⟩

/-- 例D.10 の主張。本文の二元体では対角上の和が倍元なので像が零部分加群になる。 -/
theorem map_sumTwo_fixed :
    (fixed (exchange (ZMod 2))).map sumTwo = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot, sumTwo_apply, (fixed_iff x).mp hx, ZModModule.add_self]

/-- 例D.10 の非完全性。本文の自明作用で固定される 1 に不変な原像がない。 -/
theorem sumTwo_not_surjOn_fixed :
    ¬ Set.SurjOn sumTwo (fixed (exchange (ZMod 2)))
      (fixed (LinearMap.id : Module.End (ZMod 2) (ZMod 2))) := by
  intro h
  have h1 : (1 : ZMod 2) ∈ (fixed (exchange (ZMod 2))).map sumTwo :=
    h (show (1 : ZMod 2) ∈ fixed (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) from rfl)
  rw [map_sumTwo_fixed, Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- 例D.10 の二元体では、不変部分への制限は全射を保たない。
同変な和写像そのものの全射性は `sumTwo_surjective` で得る。 -/
theorem not_surjective_fixedMap_sumTwo :
    ¬ Function.Surjective (fixedMap sumTwo sumTwo_equivariant) := by
  intro h
  apply sumTwo_not_surjOn_fixed
  intro y hy
  obtain ⟨x, e⟩ := h ⟨y, hy⟩
  exact ⟨x.val, x.property, congrArg Subtype.val e⟩

end SHIGURE.Diagnostic.Swap
