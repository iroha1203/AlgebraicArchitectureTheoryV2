import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyGlue
import Formal.SHIGURE.Part5.Transport.ProtocolBaseRoutes

/-!
# 構成14.10b　切断で印を付けた protocol

## Implementation notes

各局所分裂実現の担体を含む相対 Zariski 層の圏で記録を扱う。
局所の印の貼り合わせ、比較の両端と観測による貼り合わせの保存を確認する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)

open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ ZariskiSheaf X}

/-- 第4章の切断で印を付けた解族関手。 -/
def solutions {L : Type v} [Quiver.{v} L] (j : L ⥤q V)
    (d : Probe O (sections U)) (p : EndpointChoice) (a : ModelGroupoid (Over O)) :
    d.Sol p a ⥤ (d.keep j).Sol p ((select j O).core.obj a) := d.solutions j p a

/-- 係数変更では各印を制限する。 -/
theorem mark_send (x : Step O (sections U)) (a : Paths V) :
    (send (pull f) (mark f g) x).mark a =
      (x.src.left.obj a).val.map g.op (x.mark a) := rfl

/-- 印の像を観測した切断も同じ制限となる。 -/
theorem value (x : Step O (sections U)) (a : Paths V) :
    (send (pull f) (mark f g) x).value a =
      (O.obj a).val.map g.op (x.value a) := value_send _ _ _ _

variable {R : Sieve U} (h : R ∈ (Scheme.zariskiTopology.over X) U)
    {x y : Step O (sections U)} (a : Paths V)
    (t : Presieve.FamilyOfElements (x.src.left.obj a).val R.arrows) (ht : t.Compatible)
    (e : x.mark a = glue h t ht)

include e in
/-- 比較した印は、全ての局所的な印を比較してから貼り合わせた切断。 -/
theorem comparison_glue (c : x ⟶ y) :
    y.mark a = glue h (t.map (c.left.hom.app a).val) (ht.map (c.left.hom.app a).val) := by
  rw [← c.points a,e]
  exact map_glue h t ht _

include e in
/-- 評価値は各被覆片で状態写像と観測を適用した値の貼り合わせ。 -/
theorem observation_glue :
    x.value a = glue h (t.map (x.h a ≫ x.dst.obs a).val) (ht.map (x.h a ≫ x.dst.obs a).val) := by
  change (sections U).map (x.h a ≫ x.dst.obs a) (x.mark a) = _
  rw [e]
  exact map_glue h t ht _

end SHIGURE.Transport.Execution.Marked.Change.Copy
