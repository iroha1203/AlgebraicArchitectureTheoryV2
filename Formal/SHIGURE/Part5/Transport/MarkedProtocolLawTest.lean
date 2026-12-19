import Formal.SHIGURE.Part5.Transport.MarkedProtocolSwap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolJoin

/-!
# 構成14.10b　同じ担体で Law を外す検査

## Implementation notes

二点を交換するループの実行だけを観測に反映しない場合を扱う。
状態写像は全ての辺と観測を保つが、両端の観測は自然ではない。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

namespace Check
open SHIGURE.Transport.Execution.Swap

/-- 二点を区別し、辺の作用を恒等とする観測対象。 -/
def bits : Paths (Quiver.SingleObj Unit) ⥤ Type := (Functor.const _).obj Bool

/-- 観測は状態をそのまま返し、経路は交換による実行とする。 -/
def mismatch : State bits := ⟨states.toPrefunctor,fun _ => id⟩

/-- ループの観測自然性が破れるので Law に違反する。 -/
theorem unlawful : ¬ mismatch.Lawful :=
  fun h => Bool.false_ne_true (congrFun (h.naturality loop) false).symm

/-- Law 違反も許す生の記録。 -/
def bad : Step bits (𝟭 (Type)) := ⟨mismatch,mismatch,fun _ => 𝟙 _,fun _ => false⟩

/-- 状態写像だけなら全経路と観測を保つ。 -/
theorem preserves {a b : Paths (Quiver.SingleObj Unit)} (f : a ⟶ b) :
    bad.src.left.map f ≫ bad.h b = bad.h a ≫ bad.dst.left.map f ∧
      bad.h a ≫ bad.dst.obs a = bad.src.obs a :=
  ⟨(Category.comp_id _).trans (Category.id_comp _).symm,Category.id_comp _⟩

/-- 一方の端だけでもこの違反があれば許容されない。 -/
theorem invalid : ¬ allowed (Tree.single bad) := fun h => unlawful h.src

/-- 空経路だけを残すと観測の自然性も満たす。 -/
theorem lawful_after : ((State.pull (paths inclusion) bits).obj mismatch).Lawful where
  map_id a := (paths inclusion ⋙ states).map_id a
  map_comp e f := (paths inclusion ⋙ states).map_comp e f
  naturality e := by
    cases e with
    | nil => rfl
    | cons _ f => exact False.elim f.property

/-- 辺を忘れると同じ生記録が許容される。 -/
theorem valid_after :
    allowed ((restrict inclusion bits (𝟭 (Type))).obj (Tree.single bad)) :=
  ⟨lawful_after,lawful_after,fun e => False.elim e.property,fun _ => rfl⟩

/-- 同じ観測で状態操作も恒等にした protocol。 -/
def good : Over bits := Over.mk (𝟙 bits)

/-- 印だけを変えた許容恒等記録。 -/
def marked (x : Bool) : Raw bits (𝟭 (Type)) := unit ⟨good,fun _ => x⟩

end Check

end SHIGURE.Transport.Execution.Marked
