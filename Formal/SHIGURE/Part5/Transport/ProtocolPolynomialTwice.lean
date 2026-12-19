import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialKeep

/-!
# 構成14.10b　二段の辺の忘却と全節の比較

## Implementation notes

線形性と次数条件を忘れた像から、すべての記録とその比較が一意に定まる。
経路圏に依存する対象の型を変えず、共通の忘却で二段の制限を照合する。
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

/-- 全節の比較の忠実性。 -/
instance underlying_faithful (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    (underlying d O P).Faithful where
  map_injective {x y} a b h := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        exact congrArg Tree.Hom.mk (funext fun k =>
          Part.Hom.ext (congrFun (Tree.Hom.mk.inj h) k))

variable (j : L ⥤q V) {W : Type v} [Quiver.{v} W] (k : W ⥤q L)
    (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u)

/-- 線形比較を共通の記録の比較として読むと、同じ辺の制限が得られる。 -/
theorem keep_underlying :
    keep j d O P ⋙ underlying (d.keep j) (paths j ⋙ O) P =
      underlying d O P ⋙ restrict j O P :=
  (Tree.map_comp (keepPart j d O P) (Part.forget _ _ _)).trans
    (Tree.map_comp (Part.forget d O P) (steps j O P)).symm

/-- 二段の制限は各節の全ての構造と写像で直接の制限に等しい。 -/
theorem keep_twice :
    HEq (keep j d O P ⋙ keep k (d.keep j) (paths j ⋙ O) P ⋙
      underlying ((d.keep j).keep k) (paths k ⋙ paths j ⋙ O) P)
      (keep (k ⋙q j) d O P ⋙ underlying (d.keep (k ⋙q j)) (paths (k ⋙q j) ⋙ O) P) := by
  rw [keep_underlying,keep_underlying]
  refine HEq.trans (heq_of_eq (congrArg (fun H => H ⋙ restrict k (paths j ⋙ O) P)
    (keep_underlying j d O P))) ?_
  refine HEq.trans (heq_of_eq (congrArg (fun H => underlying d O P ⋙ H)
    (Tree.map_comp (steps j O P) (steps k (paths j ⋙ O) P)))) ?_
  change HEq (underlying d O P ⋙ Tree.map (alongStep (paths k ⋙ paths j) O P))
    (underlying d O P ⋙ Tree.map (alongStep (paths (k ⋙q j)) O P))
  rw [paths_comp]

end SHIGURE.Transport.Execution.Marked.Poly
