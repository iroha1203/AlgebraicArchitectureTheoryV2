import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialComponents
import Formal.SHIGURE.Part5.Transport.ProtocolBaseSquare

/-!
# 構成14.10b　辺の制限と係数変更の二経路

## Implementation notes

両経路での比較射は全節で元の線形比較の係数変更を制限する。
値条件には残した位置で部分関手の仮定を用いる。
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

/-- 辺を先に忘れる経路。 -/
def across : Sol d e p a ⥤ Sol (d.keep j) ((Change.target (pull f) Q e r).keep j) p
    ((selectModel j d (O ⋙ pull f)).core.obj ((pullModel f d O).core.obj a)) :=
  solutions j d e p a ⋙ baseSolutions f η (d.keep j) (e.keep j)
    (Change.regions (pull f) j e r) (Change.regions_map (pull f) η j e r hr) p
    ((selectModel j d O).core.obj a)

/-- 係数を先に変える経路。 -/
def down : Sol d e p a ⥤ Sol (d.keep j) ((Change.target (pull f) Q e r).keep j) p
    ((selectModel j d (O ⋙ pull f)).core.obj ((pullModel f d O).core.obj a)) :=
  baseSolutions f η d e r hr p a ⋙
    solutions j d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a)

end SHIGURE.Transport.Execution.Marked.Poly
