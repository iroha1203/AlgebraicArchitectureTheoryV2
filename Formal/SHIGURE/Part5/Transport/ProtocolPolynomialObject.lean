import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRoutes

/-!
# 構成14.10b　解に付随する実際の記録と値の一致

## Implementation notes

合成した関手の各射影を、型付きの木と観測値の積に落として比較する。
証明成分の選択に依存しない形で各射影を計算する。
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

/-- 制限と係数変更で木の全体を保つ。 -/
theorem across_obj (x : Sol d e p a) :
    ((across j f η d e r hr p a).obj x).fst.fst.obj =
    (baseChange f η (d.keep j) (paths j ⋙ O)).obj ((keep j d O P).obj x.fst.fst.obj) := rfl

/-- 係数変更と制限で木の全体を保つ。 -/
theorem down_obj (x : Sol d e p a) :
    ((down j f η d e r hr p a).obj x).fst.fst.obj =
    (keep j d (O ⋙ pull f) Q).obj ((baseChange f η d O).obj x.fst.fst.obj) := rfl

/-- 解に残る全ての段階の一致。 -/
theorem same_record (x : Sol d e p a) :
    ((across j f η d e r hr p a).obj x).fst.fst = ((down j f η d e r hr p a).obj x).fst.fst :=
  ObjectProperty.FullSubcategory.ext ((across_obj j f η d e r hr p a x).trans
    ((congrArg (fun F => F.obj x.fst.fst.obj) (keep_change j f η d O)).trans
      (down_obj j f η d e r hr p a x).symm))

end SHIGURE.Transport.Execution.Marked.Poly
