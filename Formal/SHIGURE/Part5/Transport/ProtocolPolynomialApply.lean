import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedEquality
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCoordinates
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCompare

/-!
# 構成14.10b　係数代数上の解族の輸送

## Implementation notes

構成14.10b の印を実際の相対テストで取り、係数変更の自然変換を
加群層の切断から構成する。指定部分を持つ場合も同じ変換を用いる。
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
variable {K : Type w} [Category.{z} K]

variable {T S : Scheme.{u}} {q : T ⟶ X} {g : S ⟶ Y}
    (j : L ⥤q V) (f : Y ⟶ X) (t : Over.mk (g ≫ f) ⟶ Over.mk q)
    (d : Bounds V) (e : Probe O (points q))
    (r : ∀ i : e.J, Set ((points g).obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : e.J, Set.MapsTo ((mark f t).app (O.obj i.val)) (e.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Model d O))

/-- 全テストにおける構成14.10b の辺の忘却と係数変更の自然同型。 -/
def solutionIso :
    across j f (mark f t) d e r hr p a ≅ down j f (mark f t) d e r hr p a :=
  eqToIso (interchange j f (mark f t) d e r hr p a)

/-- 固定同定を加えた場合の交換同型。 -/
def fixedSolutionIso (b : K ⥤ Paths L) (s : EndpointChoice) (D : Piece (b ⋙ paths j ⋙ O)) :
    fixedAcross j f (mark f t) d e r hr p a b s D ≅
      fixedDown j f (mark f t) d e r hr p a b s D :=
  eqToIso (fixed_interchange j f (mark f t) d e r hr p a b s D)

end SHIGURE.Transport.Execution.Marked.Poly
