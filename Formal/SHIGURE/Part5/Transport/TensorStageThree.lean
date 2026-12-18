import Formal.SHIGURE.Part5.Transport.TensorStagePair
import Formal.SHIGURE.Part5.Transport.TensorCoherenceTriple

/-!
# 定理14.2　グラフの式を用いる三段階の係数変更

## Implementation notes

前二段をまとめる経路では最後の係数で一度だけ交換する。
後二段をまとめる経路は各段でグラフを再計算してから、翻訳先の図式の
係数をまとめて引き戻す。担体上の比較には第4章の三段階の等式を用いる。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause.Stage
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  {P Q : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k P Q}
  {d : Translation i} {A : Diagrams k Q}
  (u : ∀ p, Function.Injective (project ((d.graph p).eval A)))

section Last
variable [Algebra k U] (z : Stage d A U) {X : Diagrams k P}
  (m : ∀ p, Function.Injective ((X.dom p).subtype.baseChange U))
  (w : X ⟶ d.reduct A u)

/-- 先行する射を係数変更してから最後の交換を行う。 -/
def last : (show Diagrams U P from extendTensorAt U X m) ⟶
    (d.change (algebraMap k U)).reduct z.model (z.unique u) :=
  extendTensorMapAt (A := X) (B := d.reduct A u) m z.target w ≫ (z.comparison u).hom

/-- 先行する射の係数変更が担体に残る。 -/
theorem last_onSort (s : P.SortType) :
    ((last u z m w).val s).hom = ((w.val s).hom).baseChange U := by
  rw [last, tensor_comp_sort, comparison_onSort, extendTensorMapAt_onSort]
  rfl

end Last

variable [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k U] [Algebra S U] [IsScalarTower k S U]
  [Algebra R U] [IsScalarTower k R U] [IsScalarTower R S U]
  (c : Stage d A R) (g : Stage d A S) (f : Stage d A U)
  (p : Stage (d.change (algebraMap k R)) c.model S)
  (t : Stage ((d.change (algebraMap k R)).change (algebraMap R S)) p.model U)

/-- 最初の二段をまとめて交換する射。 -/
def firstTwo :
    tensorThreeObject (d.reduct A u) c.target g.target f.target ⟶
      (d.change (algebraMap k U)).reduct f.model (f.unique u) :=
  let D := d.reduct A u
  let m := tensor_tower_injective (extendTensorAt R D c.target)
    (tensor_tower_injective D c.target g.target) (tensor_tower_injective D c.target f.target)
  extendTensorMapAt m (tensor_tower_injective D g.target f.target)
    (tensorTowerAt D c.target g.target).hom ≫
    (tensorTowerAt D g.target f.target).hom ≫ (f.comparison u).hom

/-- 最初の二段をまとめる射の成分。 -/
theorem firstTwo_onSort (s : P.SortType) :
    ((firstTwo u c g f).val s).hom =
      (scalarTower (k := k) (R := S) (S := U) (M := A.carrier (i.onSort s))).toLinearMap.comp
        ((scalarTower (k := k) (R := R) (S := S) (M := A.carrier (i.onSort s))).toLinearMap.baseChange U) := by
  simp only [firstTwo, tensor_comp_sort, extendTensorMapAt_onSort, comparison_onSort,
    tensorTowerAt_onSort]
  rfl

/-- 三つの交換を順に施してから、後の二段を先にまとめる射。 -/
def lastTwo :
    tensorThreeObject (d.reduct A u) c.target g.target f.target ⟶
      (d.change (algebraMap k U)).reduct f.model (f.unique u) :=
  let D := d.reduct A u
  let m := tensor_tower_injective (extendTensorAt R D c.target)
    (tensor_tower_injective D c.target g.target) (tensor_tower_injective D c.target f.target)
  let j := ((d.change (algebraMap k R)).change (algebraMap R S)).change (algebraMap S U)
  let v := (d.unique_change_triple R S f.model).mpr (f.unique u)
  last (p.unique (c.unique u)) t m (steps u c g p) ≫
    j.map ((tensorTowerAt c.model p.source (tensor_tower_injective A c.source f.source)).hom ≫
        (tensorTowerAt A c.source f.source).hom)
      (t.unique (p.unique (c.unique u))) v ≫
    eqToHom (d.reduct_change_triple R S f.model v (f.unique u))

/-- 後二段をまとめる射の成分。 -/
theorem lastTwo_onSort (s : P.SortType) :
    ((lastTwo u c g f p t).val s).hom =
      (scalarTower (k := k) (R := R) (S := U) (M := A.carrier (i.onSort s))).toLinearMap.comp
        (scalarTower (k := R) (R := S) (S := U) (M := R ⊗[k] A.carrier (i.onSort s))).toLinearMap := by
  simp only [lastTwo, tensor_comp_sort, last_onSort, steps_onSort, LinearMap.baseChange_id,
    Translation.map_onSort, tensorTowerAt_onSort, tensor_transport_sort]
  rfl

/-- 定理14.2 の三段階の整合。原始の指定部分加群と各翻訳の値を保つ射の等式。 -/
theorem triple : firstTwo u c g f = lastTwo u c g f p t := by
  apply TensorDomainStructure.hom_ext
  intro s
  exact (firstTwo_onSort u c g f s).trans
    ((scalarTower_three (k := k) (R := R) (S := S) (T := U) (M := A.carrier (i.onSort s))).trans
      (lastTwo_onSort u c g f p t s).symm)

end SHIGURE.Transport.TensorClause.Stage
