import Formal.SHIGURE.Part5.Transport.MarkedProtocolRestriction
import Formal.SHIGURE.Part5.Transport.ProtocolSwap

/-!
# 構成14.10b　交換を忘れたときの許容条件

## Implementation notes

例14.7 の同じ一頂点観測図式と同じ印で状態写像だけを変える。
定数の生記録は元では許容されず、辺の制限後に意味射になる。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Swap
open SHIGURE.Transport.Execution.Swap

/-- 交換を持つ両端に同じ印を置く恒等記録。 -/
def same : Step observation (𝟭 (Type)) where
  src := State.underlying protocol
  dst := State.underlying protocol
  h _ := 𝟙 _
  mark _ := false

/-- 恒等写像は交換の辺と観測をともに保つ。 -/
theorem same_valid : same.Valid :=
  ⟨State.lawful protocol,State.lawful protocol,
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,fun _ => Category.id_comp _⟩

/-- 状態を一つに潰す、同じ両端と印を持つ記録。 -/
def collapse : Step observation (𝟭 (Type)) :=
  { same with h := fun _ _ => false }

/-- 交換の生成辺で保存式が破れる。 -/
theorem collapse_invalid : ¬ collapse.Valid := by
  intro h
  exact Bool.false_ne_true (congrFun (h.edge (Quiver.SingleObj.toHom ())) false)

/-- 取り除いた辺の式は制限先で要求されない。 -/
theorem collapse_valid : (collapse.keep inclusion).Valid :=
  ⟨State.lawful_pull (paths inclusion) (State.lawful protocol),
    State.lawful_pull (paths inclusion) (State.lawful protocol),
    fun e => False.elim e.property,fun _ => rfl⟩

/-- 許容記録から得た実際の定数射は例14.7 の制限の像に入らない。 -/
theorem not_in_image :
    (collapse.keep inclusion).arrow collapse_valid ∉
      Set.range (forgetEdge.map (X := protocol) (Y := protocol)) := by
  have h : (collapse.keep inclusion).arrow collapse_valid = constant false := by
    apply Over.OverMorphism.ext
    rfl
  rw [h]
  exact constant_not_mem_range _

end SHIGURE.Transport.Execution.Marked.Swap
