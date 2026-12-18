import Formal.SHIGURE.Part5.Transport.ScalarAdjunction

/-!
# 補題14.6a　単位と余単位の計算

## Implementation notes

随伴から生成された自然変換を、任意の代数射で誘導するスカラー作用のもとで読む。
これにより解釈の左随伴との混合比較に同じ単位と余単位を使える。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
  (single : SingleOutput P) {A B : CommAlgCat.{u} k} (b : A ⟶ B)

/-- 単位は係数 1 の純テンソルへの写像。 -/
theorem unit_apply (X : Models P A) (i : P.signature.SortType) (x : X.obj.carrier i) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((adjunction P single b).unit.app X).hom.onSort i x = (1 : B) ⊗ₜ[A] x := rfl

/-- 余単位は純テンソルに対する係数の作用。 -/
theorem counit_apply (Y : Models P B) (i : P.signature.SortType) (s : B) (y : Y.obj.carrier i) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((adjunction P single b).counit.app Y).hom.onSort i
      (s ⊗ₜ[A] (show (restrict A Y.obj).carrier i from y)) = s • y := rfl

/-- モデルの構造射としての二つの三角恒等式。 -/
theorem triangles (X : Models P A) (Y : Models P B) :
    let F := coefficientChange P b
    let U := restriction P b single
    let h := adjunction P single b
    F.map (h.unit.app X) ≫ h.counit.app (F.obj X) = 𝟙 _ ∧
      h.unit.app (U.obj Y) ≫ U.map (h.counit.app Y) = 𝟙 _ :=
  ⟨(adjunction P single b).left_triangle_components X,
    (adjunction P single b).right_triangle_components Y⟩

end SHIGURE.Transport.Multilinear
