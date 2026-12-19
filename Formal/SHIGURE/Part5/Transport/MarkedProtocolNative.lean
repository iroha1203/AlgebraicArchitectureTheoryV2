import Formal.SHIGURE.Part5.Transport.MarkedProtocolObstruction
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　集合モデルの解族と非可逆性

## Implementation notes

例14.7 の自由実行圏と同じ制限関手を定理14.10 に渡す。
終域を固定した解では比較を許しても持ち上がらない定数記録がある。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

/-- 集合モデル。印は状態そのもので、観測値も指定された集合の元。 -/
def native {V U : Type u} [Quiver.{u} V] [Quiver.{u} U] (j : U ⥤q V)
    {O : Paths V ⥤ Type u} (d : Probe O (𝟭 (Type u))) (p : EndpointChoice)
    (a : ModelGroupoid (Protocol O)) :
    d.Sol p a ⥤ (d.keep j).Sol p ((restriction (paths j) O).core.obj a) :=
  d.solutions j p a

namespace Swap
open SHIGURE.Transport.Execution.Swap

/-- 唯一の頂点の観測を用いる。 -/
def probe : Probe observation (𝟭 (Type)) := ⟨Set.univ,fun _ => Set.univ⟩

/-- 終域を二点の交換に固定する。 -/
def point : ModelGroupoid (Protocol observation) := ⟨protocol⟩

/-- 制限前の恒等記録は解を与える。 -/
def identitySolution : probe.Sol .target point :=
  conditionalFiberObj _ _ _ _ ⟨Tree.single same,same_valid⟩ (Iso.refl _)
    ⟨probe.measure (Tree.single same),fun _ => Set.mem_univ _⟩ rfl

/-- 辺を忘れた後の定数記録は同じ制限された終域の解となる。 -/
def constantSolution : (probe.keep inclusion).Sol .target (forgetEdge.core.obj point) :=
  conditionalFiberObj _ _ _ _ ⟨Tree.single (collapse.keep inclusion),collapse_valid⟩
    (Iso.refl _) ⟨(probe.keep inclusion).measure (Tree.single (collapse.keep inclusion)),
    fun _ => Set.mem_univ _⟩ rfl

/-- 比較による同一視を許しても解族関手は本質的全射ではない。 -/
theorem not_essSurj : ¬ (native inclusion probe .target point).EssSurj := by
  intro h
  obtain ⟨x,⟨e⟩⟩ := h.mem_essImage constantSolution
  exact no_lift (step x.fst.fst) (valid x.fst.fst) x.fst.iso.hom.iso
    (Tree.top e.hom.fst.fst.hom)

end Swap
end SHIGURE.Transport.Execution.Marked
