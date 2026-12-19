import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialIdentification

/-!
# 構成14.10b　解族関手の交換式

## Implementation notes

木の関手の交換式から各比較の一致を導き、二つの引き戻しの射の外延性を使う。
固定同定を保つ各線形比較まで同じになる。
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

/-- 等しい関手の同じ射における値。 -/
theorem map_heq {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    (h : F = G) {x y : A} (c : x ⟶ y) : HEq (F.map c) (G.map c) := by
  cases h
  rfl

/-- 許容された記録の比較を型付きの木で比較する。 -/
theorem admitted_heq {x y z w : Admitted d O P} (hx : x = z) (hy : y = w)
    {a : x ⟶ y} {b : z ⟶ w} (h : HEq a.hom b.hom) : HEq a b := by
  subst z w
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

/-- 制限後に係数変更した全節の線形比較。 -/
theorem across_map {x y : Sol d e p a} (c : x ⟶ y) :
    HEq ((across j f η d e r hr p a).map c).fst.fst.hom
      ((keep j d O P ⋙ baseChange f η (d.keep j) (paths j ⋙ O)).map c.fst.fst.hom) := HEq.rfl

/-- 係数変更後に制限した全節の線形比較。 -/
theorem down_map {x y : Sol d e p a} (c : x ⟶ y) :
    HEq ((down j f η d e r hr p a).map c).fst.fst.hom
      ((baseChange f η d O ⋙ keep j d (O ⋙ pull f) Q).map c.fst.fst.hom) := HEq.rfl

/-- 二つの経路が送る全ての比較は一致する。 -/
theorem arrows {x y : Sol d e p a} (c : x ⟶ y) :
    HEq ((across j f η d e r hr p a).map c) ((down j f η d e r hr p a).map c) :=
  comparison_ext (objects j f η d e r hr p a x) (objects j f η d e r hr p a y)
    (admitted_heq _ (same_record j f η d e r hr p a x) (same_record j f η d e r hr p a y)
      ((across_map j f η d e r hr p a c).trans
        ((map_heq (keep_change j f η d O) c.fst.fst.hom).trans
          (down_map j f η d e r hr p a c).symm)))

/-- 構成14.10b の多項式方式での辺の忘却と係数変更の整合。 -/
theorem interchange : across j f η d e r hr p a = down j f η d e r hr p a :=
  functor_ext (objects j f η d e r hr p a) (arrows j f η d e r hr p a)

end SHIGURE.Transport.Execution.Marked.Poly
