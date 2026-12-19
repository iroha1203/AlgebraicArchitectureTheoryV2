import Formal.SHIGURE.Part5.Transport.MarkedProtocolRules
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSwap

/-!
# 構成14.10b　印と木を持つ実際の規則の検査

## Implementation notes

交換の図式上の恒等写像を二段重ねる。印だけが異なる場合は
中間図式が同じでも合成できない。木の形も一段と二段を区別する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Swap
open SHIGURE.Transport.Execution.Swap SHIGURE.ConstrainedChanges

/-- 偽に印を付けた一段。 -/
def first : Raw observation (𝟭 (Type)) := Tree.single same

/-- 真に印を付けた一段。 -/
def other : Raw observation (𝟭 (Type)) := Tree.single {same with mark := fun _ => true}

/-- 印が合う恒等記録。 -/
theorem fits : Fits first first := ⟨rfl,fun _ => rfl⟩

/-- 中間図式が同じでも印が合わなければ適用域に入らない。 -/
theorem fails : ¬ Fits first other :=
  fun h => Bool.false_ne_true (h.next ((paths inclusion).obj vertex))

/-- 記録の制限は実際に二段階の記録を区別する。 -/
theorem distinct : IsEmpty ((restrict inclusion observation (𝟭 (Type))).obj
      (compose first first fits) ⟶ (restrict inclusion observation (𝟭 (Type))).obj first) := by
  rw [compose_restrict]
  exact Tree.no_join_single ((restrict inclusion observation (𝟭 (Type))).obj first)
    ((restrict inclusion observation (𝟭 (Type))).obj first) _ (same.keep inclusion)

/-- 定数記録を規則の出力型で制限すると許容条件の反映が破れる。 -/
theorem not_reflect :
    let c := Tree.single collapse
    ¬ allowed c ∧ allowed ((transport inclusion observation (𝟭 (Type))).onData () c) :=
  ⟨collapse_invalid,collapse_valid⟩

end SHIGURE.Transport.Execution.Marked.Swap
