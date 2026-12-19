import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialObject
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFiberExt

/-!
# 構成14.10b　両経路による固定同定と評価値の一致

## Implementation notes

二経路の等号を実際の線形な同定と観測値から組み立てる。
選択した端点に依存する射の型は、端点ごとに意味圏の合成を比較する。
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
variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (e : Probe O P) (r : ∀ i : e.J, Set (Q.obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : e.J, Set.MapsTo (η.app (O.obj i.val)) (e.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Model d O))

/-- 輸送する順序にかかわらず値条件を満たす同じ観測値を得る。 -/
theorem same_value (x : Sol d e p a) :
    ((across j f η d e r hr p a).obj x).snd.as.val =
      ((down j f η d e r hr p a).obj x).snd.as.val := by
  let y := (solutions j d e p a).obj x
  let z := (baseSolutions f η d e r hr p a).obj x
  have ha := base_value f η (d.keep j) (e.keep j)
    (Change.regions (pull f) j e r) (Change.regions_map (pull f) η j e r hr) p _ y
  have hb := solutions_value j d (Change.target (pull f) Q e r) p _ z
  exact ha.trans ((Change.values_square (pull f) η j e r x.snd.as.val).trans hb.symm)

/-- 辺を忘れてから係数変更する経路の同定。 -/
theorem across_iso (x : Sol d e p a) :
    HEq ((across j f η d e r hr p a).obj x).fst.iso.hom.iso.hom
      ((pullModel f (d.keep j) (paths j ⋙ O)).map
        ((selectModel j d O).map x.fst.iso.hom.iso.hom)) := by
  have hy := base_iso f η (d.keep j) (e.keep j)
    (Change.regions (pull f) j e r) (Change.regions_map (pull f) η j e r hr) p _
    ((solutions j d e p a).obj x)
  refine hy.trans ?_
  cases p <;> exact heq_of_eq (congrArg (pullModel f (d.keep j) (paths j ⋙ O)).map
    (eq_of_heq (solutions_iso j d e _ a x)))

/-- 係数変更してから辺を忘れる経路の同定。 -/
theorem down_iso (x : Sol d e p a) :
    HEq ((down j f η d e r hr p a).obj x).fst.iso.hom.iso.hom
      ((selectModel j d (O ⋙ pull f)).map
        ((pullModel f d O).map x.fst.iso.hom.iso.hom)) := by
  have hz := solutions_iso j d (Change.target (pull f) Q e r) p _
    ((baseSolutions f η d e r hr p a).obj x)
  refine hz.trans ?_
  cases p <;> exact heq_of_eq (congrArg (selectModel j d (O ⋙ pull f)).map
    (eq_of_heq (base_iso f η d e r hr _ a x)))

/-- 両端それぞれについて実際の固定同定が一致する。 -/
theorem identification (x : Sol d e p a) :
    HEq ((across j f η d e r hr p a).obj x).fst.iso.hom.iso.hom
      ((down j f η d e r hr p a).obj x).fst.iso.hom.iso.hom :=
  (across_iso j f η d e r hr p a x).trans (down_iso j f η d e r hr p a x).symm

/-- 記録・同定・値を備えた解そのものの一致。 -/
theorem objects (x : Sol d e p a) :
    (across j f η d e r hr p a).obj x = (down j f η d e r hr p a).obj x :=
  sol_ext (same_record j f η d e r hr p a x) (identification j f η d e r hr p a x)
    (same_value j f η d e r hr p a x)

end SHIGURE.Transport.Execution.Marked.Poly
