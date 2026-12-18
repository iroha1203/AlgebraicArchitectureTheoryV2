import Formal.SHIGURE.Part5.Transport.TensorCoherenceTower
import Formal.SHIGURE.Part2.Families.AffineLawCoefficientComparison

/-!
# 定理14.2　指定定義域の交換同型と係数の単位・二段合成

## Implementation notes

係数変更ごとの交換射を合成する際に、中間の像の単射性を最終係数への単射性から
導く。係数をまとめる前の経路も三段合成で使うため個別に取り出す。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  {P Q : Signature.{u}}

/-- 恒等係数変更で全域のプログラムも指定部分加群の名前も変わらない。 -/
theorem tensor_named_scalars_id (i : SpecifiedDomainSubstitution k P Q) :
    i.mapScalars (algebraMap k k) = i := by
  refine tensor_subst_ext ?_ rfl rfl
  refine subst_ext rfl ?_ ?_
  · exact heq_of_eq (funext fun f => RealizationFamilies.tensorExpression_mapScalars_id (i.total f))
  · exact heq_of_eq (funext fun f => RealizationFamilies.tensorExpression_mapScalars_id (i.quantity f))

/-- 定理14.2 の係数単位条件。引き戻した図式の単位と交換後の単位は一致する。 -/
theorem tensor_named_coefficient_unit (i : SpecifiedDomainSubstitution k P Q) (A : Diagrams k Q) :
    (tensorNamedAt i A (tensor_unit_injective A)).hom ≫
        (domainPullback (i.mapScalars (algebraMap k k))).map (tensorUnitAt A).hom ≫
        eqToHom (congrArg (fun j => (domainPullback j).obj A) (tensor_named_scalars_id i)) =
      (tensorUnitAt ((domainPullback i).obj A)).hom := by
  apply TensorDomainStructure.hom_ext
  intro s
  rw [tensor_comp_sort, tensor_comp_sort, tensorNamedAt_onSort, tensor_pull_sort,
    tensorUnitAt_onSort, tensorUnitAt_onSort, tensor_transport_sort]
  rfl

variable [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- 指定された二つの係数変更による翻訳は合成環射による翻訳に一致する。 -/
theorem tensor_named_scalars_comp (i : SpecifiedDomainSubstitution k P Q) :
    (i.mapScalars (algebraMap k R)).mapScalars (algebraMap R S) =
      i.mapScalars (algebraMap k S) :=
  tensor_subst_ext ((mapScalars_tower i.toSubstitution (algebraMap k R) (algebraMap R S)).trans
    (congrArg i.toSubstitution.mapScalars (IsScalarTower.algebraMap_eq k R S).symm)) rfl rfl

/-- 二つの係数変更を順に交換する経路。係数をまだまとめず、三段目にも適用できる形を保つ。 -/
def tensorNamedSteps (i : SpecifiedDomainSubstitution k P Q) (A : Diagrams k Q)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) :
    let D := (domainPullback i).obj A
    let h' := tensor_named_injective i A h
    let g' := tensor_named_injective i A g
    let j := i.mapScalars (algebraMap k R)
    (show Diagrams S P from extendTensorAt S (extendTensorAt R D h') (tensor_tower_injective D h' g')) ⟶
      (domainPullback (j.mapScalars (algebraMap R S))).obj
        (extendTensorAt S (extendTensorAt R A h) (tensor_tower_injective A h g)) := by
  intro D h' g' j
  exact extendTensorMapAt (tensor_tower_injective D h' g')
      (tensor_named_injective j (extendTensorAt R A h) (tensor_tower_injective A h g))
      (tensorNamedAt i A h).hom ≫
    (tensorNamedAt j (extendTensorAt R A h) (tensor_tower_injective A h g)).hom

/-- 二回の交換の担体上の作用。係数をまとめる前なので恒等写像となる。 -/
theorem tensorNamedSteps_onSort (i : SpecifiedDomainSubstitution k P Q) (A : Diagrams k Q)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) (s : P.SortType) :
    ((tensorNamedSteps i A h g).val s).hom =
      (LinearMap.id : S ⊗[R] (R ⊗[k] A.carrier (i.onSort s)) →ₗ[S]
        S ⊗[R] (R ⊗[k] A.carrier (i.onSort s))) := by
  rw [tensorNamedSteps, tensor_comp_sort, tensorNamedAt_onSort, extendTensorMapAt_onSort,
    tensorNamedAt_onSort, LinearMap.baseChange_id]
  rfl

/-- 定理14.2 の係数二段階整合。段ごとの交換の後に係数を掛けても、
先に係数を掛けてから合成環射で交換しても、同じ図式の射を得る。 -/
theorem tensor_named_coefficient_pair (i : SpecifiedDomainSubstitution k P Q) (A : Diagrams k Q)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S)) :
    (tensorTowerAt ((domainPullback i).obj A) (tensor_named_injective i A h)
      (tensor_named_injective i A g)).hom ≫ (tensorNamedAt i A g).hom =
    tensorNamedSteps i A h g ≫
      (domainPullback ((i.mapScalars (algebraMap k R)).mapScalars (algebraMap R S))).map
        (tensorTowerAt A h g).hom ≫
      eqToHom (congrArg (fun j => (domainPullback j).obj (extendTensorAt S A g))
        (tensor_named_scalars_comp (R := R) (S := S) i)) := by
  apply TensorDomainStructure.hom_ext
  intro s
  simp only [tensor_comp_sort, tensorNamedSteps_onSort, tensorNamedAt_onSort, tensor_pull_sort,
    tensorTowerAt_onSort, tensor_transport_sort]
  rfl

end SHIGURE.Transport
