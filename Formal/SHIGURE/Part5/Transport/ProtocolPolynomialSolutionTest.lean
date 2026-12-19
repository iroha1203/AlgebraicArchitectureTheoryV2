import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialApply
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelTest
import Mathlib.Data.ZMod.Basic

/-!
# 構成14.10b　二乗を含む固定端解の係数変更

## Implementation notes

整数上の直線における二乗ループの恒等記録を実際の両経路に渡す。
二元体では点での二乗が恒等になっても、記録は全テストの作用を保持する。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

namespace Test
open Change.Loop SHIGURE.Transport.Execution.Swap SheafPolynomialQuadraticExamples

/-- 零切断に印を付けた二乗ループ。 -/
def input : Initial (bound 2) (obs axis) (points (𝟙 base)) :=
  ⟨⟨model power readZero observed,fun _ => (0 : ModulePoint line (𝟙 base))⟩,fits⟩

/-- ループの零観測を指定する。 -/
def probe : Probe (obs axis) (points (𝟙 base)) :=
  ⟨Set.univ,fun _ => {(0 : ModulePoint line (𝟙 base))}⟩

/-- 始域を二乗ループに固定する。 -/
def anchor : ModelGroupoid (Model (bound 2) (obs axis)) :=
  ⟨⟨input.val.1,input.property⟩⟩

/-- 条件付き解への適用例。 -/
def witness : Sol (bound 2) probe .source anchor :=
  conditionalFiberObj _ _ _ _ ⟨single input,valid_single input⟩ (Iso.refl _)
    ⟨probe.measure (original (single input)),fun _ => rfl⟩ rfl

/-- 二元体への実際の係数変更。 -/
def reduce : Spec (CommRingCat.of (ZMod 2)) ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- 構造射を整数スペクトルの上で読む。 -/
def triangle : Over.mk (𝟙 _ ≫ reduce) ⟶ Over.mk (𝟙 base) :=
  Over.homMk reduce ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- 二元体で、対応する観測値だけを残す。 -/
def region (i : probe.J) :
    Set ((points (𝟙 _)).obj ((pull reduce).obj ((obs axis).obj i.val))) :=
  {(mark reduce (g := 𝟙 _) triangle).app axis (0 : ModulePoint line (𝟙 base))}

/-- 元の評価条件の像はこの領域に入る。 -/
theorem maps (i : probe.J) :
    Set.MapsTo ((mark reduce (g := 𝟙 _) triangle).app ((obs axis).obj i.val))
      (probe.region i) (region i) :=
  fun _ h => congrArg ((mark reduce (g := 𝟙 _) triangle).app axis) h

/-- 二乗ループの固定端解を運ぶ二通りの関手が与える解は一致する。 -/
theorem commute :
    (across inclusion reduce (mark reduce (g := 𝟙 _) triangle)
      (bound 2) probe region maps .source anchor).obj witness =
    (down inclusion reduce (mark reduce (g := 𝟙 _) triangle)
      (bound 2) probe region maps .source anchor).obj witness :=
  objects inclusion reduce (mark reduce (g := 𝟙 _) triangle)
    (bound 2) probe region maps .source anchor witness

end Test

end SHIGURE.Transport.Execution.Marked.Poly
