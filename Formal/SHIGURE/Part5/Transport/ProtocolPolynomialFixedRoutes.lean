import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedComponents
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialInterchange

/-!
# 構成14.10b　指定部分付き解の二つの輸送

## Implementation notes

元の条件付き解に対する二経路の一致を用い、追加した固定同定の各指定位置を別に計算する。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v w z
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
variable {K : Type w} [Category.{z} K] (b : K ⥤ Paths L) (i : K ⥤ Paths V) (s : EndpointChoice)
variable (D : Piece (b ⋙ paths j ⋙ O))

/-- 選択した部分を固定し、辺の制限と係数変更の順に運ぶ。 -/
def fixedAcross : WithFixed d e p a (b ⋙ paths j) s D ⥤
    WithFixed (d.keep j) ((Change.target (pull f) Q e r).keep j) p
      ((selectModel j d (O ⋙ pull f)).core.obj ((pullModel f d O).core.obj a))
      b s ((Piece.change f (b ⋙ paths j ⋙ O)).obj D) :=
  fixedSolutions j d e p a b s D ⋙ baseFixedSolutions f η (d.keep j) (e.keep j)
    (Change.regions (pull f) j e r) (Change.regions_map (pull f) η j e r hr) p
    ((selectModel j d O).core.obj a) b s D

/-- 同じ固定同定と比較を係数変更と制限の順に運ぶ。 -/
def fixedDown : WithFixed d e p a (b ⋙ paths j) s D ⥤
    WithFixed (d.keep j) ((Change.target (pull f) Q e r).keep j) p
      ((selectModel j d (O ⋙ pull f)).core.obj ((pullModel f d O).core.obj a))
      b s ((Piece.change f (b ⋙ paths j ⋙ O)).obj D) :=
  baseFixedSolutions f η d e r hr p a (b ⋙ paths j) s D ⋙
    fixedSolutions j d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a)
      b s ((Piece.change f (b ⋙ paths j ⋙ O)).obj D)

/-- 固定同定の下にある解そのものは一致する。 -/
theorem fixed_first (x : WithFixed d e p a (b ⋙ paths j) s D) :
    ((fixedAcross j f η d e r hr p a b s D).obj x).fst =
      ((fixedDown j f η d e r hr p a b s D).obj x).fst :=
  objects j f η d e r hr p a x.fst

end SHIGURE.Transport.Execution.Marked.Poly
