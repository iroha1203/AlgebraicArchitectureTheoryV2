import Formal.SHIGURE.Part5.Transport.ProtocolBaseRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorMark

/-!
# 構成14.10b　テンソル方式の印と辺の輸送

## Implementation notes

加群圏の係数拡張関手における純テンソルの計算を用いる。
mathlib の左加群の規約に合わせ、本文の x ⊗ 1 を 1 ⊗ x と表す。
-/

open CategoryTheory
open scoped TensorProduct
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (b : R →+* S)

variable {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ ModuleCat.{u} R}

/-- 辺と観測を線形写像とする両端の解族関手。 -/
def solutions {U : Type v} [Quiver.{v} U] (j : U ⥤q V)
    (d : Probe O (points R)) (p : EndpointChoice) (a : ModelGroupoid (Over O)) :
    d.Sol p a ⥤ (d.keep j).Sol p ((select j O).core.obj a) := d.solutions j p a

/-- 各生成辺の二つの線形写像の積の保存。 -/
theorem edge {x : Step O (points R)} (h : x.Valid) {i j : V} (e : i ⟶ j) :
    let L : ModuleCat.{u} R ⥤ ModuleCat.{u} S := ModuleCat.extendScalars b
    L.map (x.src.left.map ((Paths.of V).map e)) ≫ L.map (x.h _) =
      L.map (x.h _) ≫ L.map (x.dst.left.map ((Paths.of V).map e)) :=
  (valid_send (ModuleCat.extendScalars b) (mark b) (x := x) h).edge e

end SHIGURE.Transport.Execution.Marked.Change.Tensor
