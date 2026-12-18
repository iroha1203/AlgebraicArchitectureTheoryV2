import Formal.SHIGURE.Part5.Transport.TensorStage
import Formal.SHIGURE.Part5.Transport.TensorClauseScalars

/-!
# 定理14.2　グラフの式で指定した引き戻しと係数の合成

## Implementation notes

図式の射の等式を各担体に移す。二段の比較は中間で原始グラフの拡大と
翻訳式の再評価を行い、最後に係数塔の同型と式の係数の同定を適用する。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause.Stage
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  {P Q : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k P Q}
  {d : Translation i} {A : Diagrams k Q}
  (u : ∀ p, Function.Injective (project ((d.graph p).eval A)))

/-- 係数の単位。変更後に引き戻した単位射は引き戻しの単位射に等しい。 -/
theorem unit :
    let c := of_flat (R := k) d A
    let j := d.change (algebraMap k k)
    let v := (d.unique_change_id A).mpr u
    (c.comparison u).hom ≫ j.map (tensorUnitAt A).hom (c.unique u) v ≫
      eqToHom (d.reduct_change_id A v u) = (tensorUnitAt (d.reduct A u)).hom := by
  intro c j v
  apply TensorDomainStructure.hom_ext
  intro s
  rw [tensor_comp_sort, tensor_comp_sort, comparison_onSort, Translation.map_onSort,
    tensorUnitAt_onSort, tensorUnitAt_onSort, tensor_transport_sort]
  rfl

variable [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  (c : Stage d A R) (g : Stage d A S) (p : Stage (d.change (algebraMap k R)) c.model S)

/-- 係数を二段に分けて順に交換する射。 -/
def steps :
    (show Diagrams S P from extendTensorAt S (extendTensorAt R (d.reduct A u) c.target)
      (tensor_tower_injective (d.reduct A u) c.target g.target)) ⟶
    ((d.change (algebraMap k R)).change (algebraMap R S)).reduct p.model (p.unique (c.unique u)) :=
  extendTensorMapAt (A := extendTensorAt R (d.reduct A u) c.target)
    (B := (d.change (algebraMap k R)).reduct c.model (c.unique u))
    (tensor_tower_injective (d.reduct A u) c.target g.target) p.target (c.comparison u).hom ≫ (p.comparison (c.unique u)).hom

/-- 各段の交換は入力テンソルの係数を変えない。 -/
theorem steps_onSort (s : P.SortType) :
    ((steps u c g p).val s).hom =
      (LinearMap.id : S ⊗[R] (R ⊗[k] A.carrier (i.onSort s)) →ₗ[S]
        S ⊗[R] (R ⊗[k] A.carrier (i.onSort s))) := by
  rw [steps, tensor_comp_sort, comparison_onSort, extendTensorMapAt_onSort,
    comparison_onSort, LinearMap.baseChange_id]
  rfl

/-- 係数の合成。両経路で翻訳を再評価し、同じ係数塔の比較射になる。 -/
theorem pair :
    let j := (d.change (algebraMap k R)).change (algebraMap R S)
    let v := (d.unique_change_pair R g.model).mpr (g.unique u)
    (tensorTowerAt (d.reduct A u) c.target g.target).hom ≫ (g.comparison u).hom =
      steps u c g p ≫ j.map (tensorTowerAt A c.source g.source).hom (p.unique (c.unique u)) v ≫
        eqToHom (d.reduct_change_pair R g.model v (g.unique u)) := by
  intro j v
  apply TensorDomainStructure.hom_ext
  intro s
  simp only [tensor_comp_sort, steps_onSort, comparison_onSort, Translation.map_onSort,
    tensorTowerAt_onSort, tensor_transport_sort]
  rfl

end SHIGURE.Transport.TensorClause.Stage
