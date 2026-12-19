import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedSolutions

/-!
# 構成14.10b　固定同定の輸送式

## Implementation notes

同定を指定部分の意味圏における実際の線形射として計算する。
係数変更では合成された二つの恒等比較を消去する。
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

/-- 辺を忘れた後の指定部分の同定は元の同定と同じ。 -/
theorem fixed_iso (D : Piece (b ⋙ paths j ⋙ O))
    (x : WithFixed d e p a (b ⋙ paths j) s D) :
    HEq ((fixedSolutions j d e p a b s D).obj x).iso.hom.iso.hom x.iso.hom.iso.hom := by
  cases s <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 二つの恒等同型と同定を合成した射。 -/
theorem cancel_ids {A : Type*} [Category A] {B C : A} (m : B ⟶ C) :
    (𝟙 B ≫ 𝟙 B) ≫ m ≫ 𝟙 C = m := by rw [Category.id_comp,Category.id_comp,Category.comp_id]

/-- 各指定位置の同定は元の線形同型の逆像。 -/
theorem base_fixed_app (D : Piece (i ⋙ O)) (x : WithFixed d e p a i s D) (z : K) :
    HEq (((baseFixedSolutions f η d e r hr p a i s D).obj x).iso.hom.iso.hom.val.left.app z)
      ((pull f).map (x.iso.hom.iso.hom.val.left.app z)) := by
  cases s <;> exact heq_of_eq (cancel_ids _)

/-- 辺を忘れた後の各指定位置での同定。 -/
theorem fixed_app (D : Piece (b ⋙ paths j ⋙ O))
    (x : WithFixed d e p a (b ⋙ paths j) s D) (z : K) :
    HEq (((fixedSolutions j d e p a b s D).obj x).iso.hom.iso.hom.val.left.app z)
      (x.iso.hom.iso.hom.val.left.app z) := by
  cases s <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 同定は全ての位置で観測を保つ。 -/
theorem fixed_obs (D : Piece (i ⋙ O)) (x : WithFixed d e p a i s D) (z : K) :
    x.iso.hom.iso.hom.val.left.app z ≫ D.obj.hom.app z =
      ((diagram d i s O P).obj x.fst.fst.fst).of.obj.hom.app z :=
  NatTrans.congr_app (Over.w x.iso.hom.iso.hom.val) z

end SHIGURE.Transport.Execution.Marked.Poly
