import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixed

/-!
# 構成14.10b　固定部分を保つ辺忘却と係数変更の交換

## Implementation notes

残る部分図式の添字 `b` を包含と合成して、同一の固定対象を二経路の出発点に置く。
解の端点同定と追加された固定同定には別々の交換式が必要になる。
固定同定は各頂点で計算してから、観測付き図式の同型の等式に戻す。
-/

open CategoryTheory
universe u v w m v' w'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)
    {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
    (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))
    {K : Type v'} [Category.{w'} K] (b : K ⥤ Paths U) (s : EndpointChoice)
    (Z : Over (b ⋙ paths j ⋙ O))

/-- 固定部分を保って辺を忘れ、残る条件に係数変更を施す経路。 -/
def fixedAcross : d.WithFixed p a (b ⋙ paths j) s Z ⥤
    ((target F Q d r).keep j).WithFixed p
      ((select j (O ⋙ F)).core.obj ((models F O).core.obj a)) b s
      ((models F (b ⋙ paths j ⋙ O)).obj Z) :=
  d.fixedSolutions j p a b s Z ⋙ fixedSolutions F η (d.keep j) (regions F j d r)
    (regions_map F η j d r hr) p ((select j O).core.obj a) b s Z

/-- 解と固定部分を係数変更してから辺を忘れる経路。 -/
def fixedDown : d.WithFixed p a (b ⋙ paths j) s Z ⥤
    ((target F Q d r).keep j).WithFixed p
      ((select j (O ⋙ F)).core.obj ((models F O).core.obj a)) b s
      ((models F (b ⋙ paths j ⋙ O)).obj Z) :=
  fixedSolutions F η d r hr p a (b ⋙ paths j) s Z ⋙
    (target F Q d r).fixedSolutions j p ((models F O).core.obj a) b s
      ((models F (b ⋙ paths j ⋙ O)).obj Z)

/-- 二経路で得られる許容記録と条件を満たす観測値は一致する。 -/
theorem fixed_objects (x : d.WithFixed p a (b ⋙ paths j) s Z) :
    ((fixedAcross F η j d r hr p a b s Z).obj x).fst.fst.fst =
      ((fixedDown F η j d r hr p a b s Z).obj x).fst.fst.fst ∧
    ((fixedAcross F η j d r hr p a b s Z).obj x).fst.snd =
      ((fixedDown F η j d r hr p a b s Z).obj x).fst.snd :=
  objects F η j d r hr p a x.fst

/-- 両経路は解が持つ端点同定にも同じ作用を与える。 -/
theorem fixed_endpoint_square (x : d.WithFixed p a (b ⋙ paths j) s Z) :
    ((fixedAcross F η j d r hr p a b s Z).obj x).fst.fst.iso.hom.iso.hom =
      ((fixedDown F η j d r hr p a b s Z).obj x).fst.fst.iso.hom.iso.hom :=
  identification F η j d r hr p a x.fst

end SHIGURE.Transport.Execution.Marked.Change
