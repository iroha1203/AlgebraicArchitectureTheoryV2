import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedRoutes

/-!
# 構成14.10b　固定同定に対する交換式

## Implementation notes

辺の制限では同定の各成分は変わらず、係数変更では同じ逆像になる。
両経路において保持した線形同型を各頂点で照合する。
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

/-- 追加した同定の成分を各指定位置で比較する。 -/
theorem fixed_identification (x : WithFixed d e p a (b ⋙ paths j) s D) (z : K) :
    HEq (((fixedAcross j f η d e r hr p a b s D).obj x).iso.hom.iso.hom.val.left.app z)
      (((fixedDown j f η d e r hr p a b s D).obj x).iso.hom.iso.hom.val.left.app z) := by
  let y := (fixedSolutions j d e p a b s D).obj x
  let t := (baseFixedSolutions f η d e r hr p a (b ⋙ paths j) s D).obj x
  have hy := base_fixed_app f η (d.keep j) (e.keep j)
    (Change.regions (pull f) j e r) (Change.regions_map (pull f) η j e r hr) p
    ((selectModel j d O).core.obj a) b s D y z
  have ht := fixed_app j d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a)
    b s ((Piece.change f (b ⋙ paths j ⋙ O)).obj D) t z
  refine hy.trans (HEq.trans ?_ ht.symm)
  cases s <;> exact (heq_of_eq (congrArg (pull f).map
    (eq_of_heq (fixed_app j d e p a b _ D x z)))).trans
    (base_fixed_app f η d e r hr p a (b ⋙ paths j) _ D x z).symm

/-- 全ての段階の比較を保つ二経路。 -/
theorem fixed_arrows {x y : WithFixed d e p a (b ⋙ paths j) s D} (c : x ⟶ y) :
    HEq ((fixedAcross j f η d e r hr p a b s D).map c).fst
      ((fixedDown j f η d e r hr p a b s D).map c).fst :=
  arrows j f η d e r hr p a c.fst

end SHIGURE.Transport.Execution.Marked.Poly
