import Formal.SHIGURE.Part5.Transport.MarkedProtocolStep

/-!
# 構成14.10b　生成グラフの制限と印

## Implementation notes

頂点や辺の選択にはその包含を用いる。証明では逆写像も全射性も使わず、
一辺の経路の計算と固定観測上の射の成分だけを使う。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 例14.7 の制限関手を任意の状態圏で用いる。 -/
def select (O : Paths V ⥤ C) : Over O ⥤ Over (paths j ⋙ O) :=
  Over.post ((Functor.whiskeringLeft _ _ C).obj (paths j))

/-- 集合の場合は第2章の protocol の制限関手そのもの。 -/
theorem select_native (O : Paths V ⥤ Type u) :
    select j O = restriction (paths j) O := rfl

namespace Step
variable (x : Step O P)

/-- 生記録から残る成分だけを取り出す。 -/
def keep : Step (paths j ⋙ O) P where
  src := (State.pull (paths j) O).obj x.src
  dst := (State.pull (paths j) O).obj x.dst
  h a := x.h ((paths j).obj a)
  mark a := x.mark ((paths j).obj a)

/-- 選択した辺の保存式と観測式は元の条件から直接得られる。 -/
theorem valid_keep (h : x.Valid) : (x.keep j).Valid :=
  ⟨State.lawful_pull _ h.src,State.lawful_pull _ h.dst,
    fun e => h.edge (j.map e),fun a => h.observe ((paths j).obj a)⟩

/-- 許容記録が表す意味射の制限。 -/
theorem arrow_keep (h : x.Valid) :
    (x.keep j).arrow (x.valid_keep j h) = (select j O).map (x.arrow h) := rfl

/-- 全ての記録で原始読み取りを頂点ごとに制限する。 -/
theorem value_keep (a : Paths U) :
    (x.keep j).value a = x.value ((paths j).obj a) := rfl

end Step
end SHIGURE.Transport.Execution.Marked
