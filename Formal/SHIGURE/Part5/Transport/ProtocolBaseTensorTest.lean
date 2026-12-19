import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensor
import Formal.SHIGURE.Part5.Transport.ProtocolSwap
import Mathlib.Data.ZMod.Basic

/-!
# 構成14.10b　整数係数の印と二元体への係数変更

## Implementation notes

例14.7 と同じループを使い、整数の恒等記録を二元体へ運ぶ。
一つの印を許容する領域と空の領域を比べ、部分関手の仮定を検査する。
-/

open CategoryTheory
open scoped TensorProduct
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
namespace Test
open SHIGURE.Transport.Execution.Swap

/-- 整数への恒等観測。 -/
def observation : Paths (Quiver.SingleObj Unit) ⥤ ModuleCat ℤ :=
  (Functor.const _).obj (ModuleCat.of ℤ ℤ)

/-- 唯一の頂点で 1 だけを許す。 -/
def probe : Probe observation (points ℤ) := ⟨Set.univ,fun _ => {(1 : ℤ)}⟩

/-- 恒等写像と印 1。 -/
def startOne : Start observation (points ℤ) :=
  ⟨Over.mk (𝟙 observation), fun _ => (1 : ℤ)⟩

/-- 始域を固定した実際の整数係数の解。 -/
def witnessOne : probe.Sol .source ⟨startOne.1⟩ :=
  conditionalFiberObj _ _ _ _ ⟨unit startOne,allowed_unit startOne⟩ (Iso.refl _)
    ⟨probe.measure (unit startOne),fun _ => rfl⟩ rfl

/-- 二元体への係数変更。 -/
abbrev extend := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ (ZMod 2))

/-- 係数変更後に対応する印の観測を許す。 -/
def region (i : probe.J) : Set ((points (ZMod 2)).obj (extend.obj (observation.obj i.val))) :=
  {(mark (algebraMap ℤ (ZMod 2))).app (observation.obj i.val) (1 : ℤ)}

/-- 印の像を指定すれば部分関手の条件を満たす。 -/
theorem maps_one (i : probe.J) :
    Set.MapsTo ((mark (algebraMap ℤ (ZMod 2))).app (observation.obj i.val))
      (probe.region i) (region i) :=
  fun _ h => congrArg ((mark (algebraMap ℤ (ZMod 2))).app (observation.obj i.val)) h

/-- 目標条件から印を除くと同じ係数変更で失敗する。 -/
theorem miss :
    ¬ Set.MapsTo ((mark (algebraMap ℤ (ZMod 2))).app (observation.obj ((paths inclusion).obj vertex)))
      (probe.region ⟨(paths inclusion).obj vertex,trivial⟩) ∅ :=
  fun h => h (x := (1 : ℤ)) rfl

/-- 同じ解の制限と係数変更を入れ替えても評価値は一致する。 -/
theorem commute :
    ((across extend (mark (algebraMap ℤ (ZMod 2))) inclusion probe region maps_one
      .source ⟨startOne.1⟩).obj witnessOne).snd =
    ((down extend (mark (algebraMap ℤ (ZMod 2))) inclusion probe region maps_one
      .source ⟨startOne.1⟩).obj witnessOne).snd :=
  (objects extend (mark (algebraMap ℤ (ZMod 2))) inclusion probe region maps_one
    .source ⟨startOne.1⟩ witnessOne).2

end Test
end SHIGURE.Transport.Execution.Marked.Change.Tensor
