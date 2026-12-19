import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSolutions

/-!
# 構成14.10b　線形な固定同定と評価値

## Implementation notes

解の同定を線形写像の同型として計算し、観測の積を各テストで読む。
合成の評価には中間の同一性と次の印の条件を用いる。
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

/-- 制限した解の観測値。 -/
theorem solutions_value (x : Sol d e p a) :
    ((solutions j d e p a).obj x).snd.as.val = e.project j x.snd.as.val := rfl

/-- 係数変更後の解の観測値。 -/
theorem base_value (x : Sol d e p a) :
    ((baseSolutions f η d e r hr p a).obj x).snd.as.val =
      Change.values (pull f) η e r x.snd.as.val := rfl

/-- 二つの固定端で、解の同定は制限した線形同型になる。 -/
theorem solutions_iso (x : Sol d e p a) :
    HEq ((solutions j d e p a).obj x).fst.iso.hom.iso.hom
      ((selectModel j d O).map x.fst.iso.hom.iso.hom) := by
  cases p <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 二つの固定端で、解の同定は係数変更した線形同型になる。 -/
theorem base_iso (x : Sol d e p a) :
    HEq ((baseSolutions f η d e r hr p a).obj x).fst.iso.hom.iso.hom
      ((pullModel f d O).map x.fst.iso.hom.iso.hom) := by
  cases p <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 適合する二段階では線形な合成でも値条件を保つ。 -/
theorem join_mem (x y : Admitted d O P) (h : Fits (original x.obj) (original y.obj))
    (hx : e.measure (original x.obj) ∈ e.condition) :
    e.measure (original (join x.obj y.obj h)) ∈ e.condition := by
  rw [original_join]
  exact e.compose_mem h y.property hx

end SHIGURE.Transport.Execution.Marked.Poly
