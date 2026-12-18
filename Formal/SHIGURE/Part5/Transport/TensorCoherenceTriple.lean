import Formal.SHIGURE.Part5.Transport.TensorCoherenceScalars

/-!
# 定理14.2　指定定義域の交換同型と三段の係数変更

## Implementation notes

三段の係数変更で左辺は内側の二段を先にまとめてから交換し、右辺は各段で
交換してから外側の二段を先にまとめる。従って各担体での等式には係数積の
結合則が必要になる。中間の像の単射性は最終係数への単射性から導く。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  {P Q : Signature.{u}} [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k U] [Algebra S U] [IsScalarTower k S U]

/-- 三段の係数拡大後に用いる翻訳の同定。最初の二段のプログラムの代入をまとめる。 -/
theorem tensor_named_scalars_three (i : SpecifiedDomainSubstitution k P Q) :
    ((i.mapScalars (algebraMap k R)).mapScalars (algebraMap R S)).mapScalars (algebraMap S U) =
      i.mapScalars (algebraMap k U) :=
  (congrArg (fun j : SpecifiedDomainSubstitution S P Q => j.mapScalars (algebraMap S U))
    (tensor_named_scalars_comp (R := R) (S := S) i)).trans
      (tensor_named_scalars_comp (R := S) (S := U) i)

variable [Algebra R U] [IsScalarTower k R U] [IsScalarTower R S U]

variable (i : SpecifiedDomainSubstitution k P Q) (A : Diagrams k Q)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((A.dom p).subtype.baseChange S))
    (f : ∀ p, Function.Injective ((A.dom p).subtype.baseChange U))

/-- 三段の係数変更を順に施した図式。中間の像上の単射性は各合成係数から得る。 -/
def tensorThreeObject : Diagrams U Q :=
  let B : Diagrams R Q := extendTensorAt R A h
  let E : Diagrams S Q := extendTensorAt S B (tensor_tower_injective A h g)
  extendTensorAt U E
    (tensor_tower_injective B (tensor_tower_injective A h g) (tensor_tower_injective A h f))

/-- 定理14.2 の左辺。最初の二つの係数を先に掛けてから、合成係数で交換する。 -/
def tensorThreeLeft :
    tensorThreeObject ((domainPullback i).obj A) (tensor_named_injective i A h)
      (tensor_named_injective i A g) (tensor_named_injective i A f) ⟶
    (domainPullback (i.mapScalars (algebraMap k U))).obj (extendTensorAt U A f) :=
  let D := (domainPullback i).obj A
  let h' := tensor_named_injective i A h
  let g' := tensor_named_injective i A g
  let f' := tensor_named_injective i A f
  let d := tensor_tower_injective (extendTensorAt R D h')
    (tensor_tower_injective D h' g') (tensor_tower_injective D h' f')
  extendTensorMapAt d (tensor_tower_injective D g' f') (tensorTowerAt D h' g').hom ≫
    (tensorTowerAt D g' f').hom ≫ (tensorNamedAt i A f).hom

/-- `tensorThreeLeft` の各担体上の作用。最後の交換は係数を変えない。 -/
theorem tensorThreeLeft_onSort (s : P.SortType) :
    ((tensorThreeLeft i A h g f).val s).hom =
      (scalarTower (k := k) (R := S) (S := U) (M := A.carrier (i.onSort s))).toLinearMap.comp
        ((scalarTower (k := k) (R := R) (S := S) (M := A.carrier (i.onSort s))).toLinearMap.baseChange U) := by
  simp only [tensorThreeLeft, tensor_comp_sort, extendTensorMapAt_onSort, tensorNamedAt_onSort,
    tensorTowerAt_onSort]
  rfl

/-- 各段の交換の最後に、先行する射を係数変更してから名前対応を適用する。
先行する射の始域を任意にして、三段分の入力テンソルの再展開を避ける。 -/
private def tensorFinalExchange (j : SpecifiedDomainSubstitution S P Q)
    {X : Diagrams S P} (E : Diagrams S Q)
    (d : ∀ p, Function.Injective ((X.dom p).subtype.baseChange U))
    (a : ∀ p, Function.Injective ((E.dom p).subtype.baseChange U))
    (w : X ⟶ (domainPullback j).obj E) :
    (show Diagrams U P from extendTensorAt U X d) ⟶
      (domainPullback (j.mapScalars (algebraMap S U))).obj (extendTensorAt U E a) :=
  extendTensorMapAt d (tensor_named_injective j E a) w ≫ (tensorNamedAt j E a).hom

/-- 最後の交換を通すと、先行する写像の係数変更が担体に残る。 -/
private theorem tensorFinalExchange_onSort (j : SpecifiedDomainSubstitution S P Q)
    {X : Diagrams S P} (E : Diagrams S Q)
    (d : ∀ p, Function.Injective ((X.dom p).subtype.baseChange U))
    (a : ∀ p, Function.Injective ((E.dom p).subtype.baseChange U))
    (w : X ⟶ (domainPullback j).obj E) (s : P.SortType) :
    ((tensorFinalExchange j E d a w).val s).hom = ((w.val s).hom).baseChange U := by
  rw [tensorFinalExchange, tensor_comp_sort, tensorNamedAt_onSort, extendTensorMapAt_onSort]
  rfl

/-- 定理14.2 の右辺。各段で交換し、終わりの二つの係数を先に掛け、翻訳を同定する。 -/
def tensorThreeRight :
    tensorThreeObject ((domainPullback i).obj A) (tensor_named_injective i A h)
      (tensor_named_injective i A g) (tensor_named_injective i A f) ⟶
    (domainPullback (i.mapScalars (algebraMap k U))).obj (extendTensorAt U A f) :=
  let D := (domainPullback i).obj A
  let h' := tensor_named_injective i A h
  let g' := tensor_named_injective i A g
  let f' := tensor_named_injective i A f
  let B : Diagrams R Q := extendTensorAt R A h
  let E : Diagrams S Q := extendTensorAt S B (tensor_tower_injective A h g)
  let a := tensor_tower_injective B (tensor_tower_injective A h g) (tensor_tower_injective A h f)
  let d := tensor_tower_injective (extendTensorAt R D h')
    (tensor_tower_injective D h' g') (tensor_tower_injective D h' f')
  let j := (i.mapScalars (algebraMap k R)).mapScalars (algebraMap R S)
  tensorFinalExchange j E d a (tensorNamedSteps i A h g) ≫
    (domainPullback (j.mapScalars (algebraMap S U))).map
      ((tensorTowerAt B (tensor_tower_injective A h g) (tensor_tower_injective A h f)).hom ≫
        (tensorTowerAt A h f).hom) ≫
    eqToHom (congrArg (fun m => (domainPullback m).obj (extendTensorAt U A f))
      (tensor_named_scalars_three (R := R) (S := S) (U := U) i))

/-- `tensorThreeRight` の各担体上の作用。各段の交換と最後の同定は恒等写像である。 -/
theorem tensorThreeRight_onSort (s : P.SortType) :
    ((tensorThreeRight i A h g f).val s).hom =
      (scalarTower (k := k) (R := R) (S := U) (M := A.carrier (i.onSort s))).toLinearMap.comp
        (scalarTower (k := R) (R := S) (S := U) (M := R ⊗[k] A.carrier (i.onSort s))).toLinearMap := by
  simp only [tensorThreeRight, tensor_comp_sort, tensorFinalExchange_onSort, tensor_pull_sort,
    tensorTowerAt_onSort, tensorNamedSteps_onSort, LinearMap.baseChange_id,
    tensor_transport_sort]
  rfl

/-- 定理14.2 の係数三段階整合。交換する順と係数をまとめる順を同時に変更できる。 -/
theorem tensor_named_coefficient_triple :
    tensorThreeLeft i A h g f = tensorThreeRight i A h g f := by
  apply TensorDomainStructure.hom_ext
  intro s
  exact (tensorThreeLeft_onSort i A h g f s).trans
    ((scalarTower_three (k := k) (R := R) (S := S) (T := U) (M := A.carrier (i.onSort s))).trans
      (tensorThreeRight_onSort i A h g f s).symm)

end SHIGURE.Transport
