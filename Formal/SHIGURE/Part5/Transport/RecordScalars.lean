import Formal.SHIGURE.Part3.SemanticChanges.TensorDeclarationContexts
import Formal.SHIGURE.Part5.Transport.TensorObservation

/-!
# 命題14.6　テンソルの宣言制限と係数の二段の変更

## Implementation notes

指定した宣言に制限した後に二段の係数変更をまとめる。
等しい関手での対象の同定を明示し、全ての構造保存射について自然性を示す。
純テンソル上の計算で、残した各 sort で使う積を特定する。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {k : Type u} [CommRing k] {P : SemanticChanges.TensorTheory.Presentation k}
  {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
  (U : SemanticChanges.TensorTheory.Context P)

/-- 宣言を抜き出した各担体上で係数を掛ける。 -/
theorem retained_product (A : Models P R) (j : U.selected.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    letI : Algebra S T := g.hom.toRingHom.toAlgebra
    letI : Algebra R T := (f ≫ g).hom.toRingHom.toAlgebra
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (t : T) (s : S) (x : A.obj.carrier (U.names.val.onSort j)),
      (((modelScalarTower U.selected f g).hom.app
        ((modelPullback U.inclusion R).obj A)).hom.onSort j) (t ⊗ₜ[S] (s ⊗ₜ[R] x)) =
        (s • t) ⊗ₜ[R] x := by
  intro t s x
  rfl

/-- 残る sort の線形写像は元の構造保存射に用いた写像である。 -/
theorem retained_map {A B : Models P R} (m : A ⟶ B) (j : U.selected.signature.SortType) :
    ((modelPullback U.inclusion R).map m).hom.onSort j = m.hom.onSort (U.names.val.onSort j) :=
  rfl

/-- 各段での交換と合成環射での交換を結ぶ第7章の可換式を、指定した宣言に適用する。 -/
theorem retained_exchange :
    (tensorRows k).CompAt f g U.inclusion.arrow.op :=
  tensorCompNatural f g U.inclusion.arrow.op

/-- 元の構造保存射に沿う係数変更の比較。制限の前後で同じ成分を抽出する。 -/
theorem retained_natural {A B : Models P R} (m : A ⟶ B) :
    let M := (modelPullback U.inclusion R).map m
    ((coefficientChange U.selected f ⋙ coefficientChange U.selected g).map M) ≫
        (modelScalarTower U.selected f g).hom.app ((modelPullback U.inclusion R).obj B) =
      (modelScalarTower U.selected f g).hom.app ((modelPullback U.inclusion R).obj A) ≫
        (coefficientChange U.selected (f ≫ g)).map M :=
  (modelScalarTower U.selected f g).hom.naturality _

end SHIGURE.Transport.Exact.Record
