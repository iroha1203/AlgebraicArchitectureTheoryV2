import Formal.SHIGURE.Part5.Transport.ScalarLaws

/-!
# 補題14.6a　実際の Law モデル上の随伴

## Implementation notes

係数を拡張した原始構造の Hom 全単射を充満部分圏に渡す。
自然性は代表元を選ばず、各担体上で純テンソルを計算して示す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ : Signature.{u}} {U V : TensorStructure R σ} {W Z : TensorStructure S σ}

/-- 源の構造保存射を前合成したときの線形延長の自然性。 -/
theorem raise_pre (f : U ⟶ V) (g : V ⟶ restrict R W) :
    raise (f ≫ g) = extendStructureMap S f ≫ raise g := by
  apply TensorStructure.Hom.ext
  funext i
  letI : Module R (W.carrier i) := (carrier R (W.carrier i)).isModule
  letI : IsScalarTower R S (W.carrier i) := tower R _
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  change s • (show W.carrier i from g.onSort i (f.onSort i x)) =
    (raise g).onSort i ((f.onSort i).baseChange S (s ⊗ₜ[R] x))
  rw [LinearMap.baseChange_tmul]
  rfl

/-- 終域の構造保存射を後合成したときの制限の自然性。 -/
theorem lower_post (f : extendStructure R S U ⟶ W) (g : W ⟶ Z) :
    lower (f ≫ g) = lower f ≫ restrictMap R g := rfl

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
  (single : SingleOutput P) {A B : CommAlgCat.{u} k} (b : A ⟶ B)

/-- 単一出力の理論のモデル間の構造射の全単射。 -/
def modelHom (X : Models P A) (Y : Models P B) :
    ((coefficientChange P b).obj X ⟶ Y) ≃ (X ⟶ (restriction P b single).obj Y) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  exact {
    toFun := fun f => ObjectProperty.homMk (hom X.obj Y.obj f.hom)
    invFun := fun g => ObjectProperty.homMk ((hom X.obj Y.obj).symm g.hom)
    left_inv := fun f => ObjectProperty.hom_ext _ ((hom X.obj Y.obj).symm_apply_apply f.hom)
    right_inv := fun g => ObjectProperty.hom_ext _ ((hom X.obj Y.obj).apply_symm_apply g.hom) }

/-- 補題14.6a。任意の k 代数射の係数拡張はスカラー制限の左随伴。 -/
def adjunction : coefficientChange P b ⊣ restriction P b single := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  exact Adjunction.mkOfHomEquiv {
    homEquiv := modelHom P single b
    homEquiv_naturality_left_symm := fun f g =>
      ObjectProperty.hom_ext _ (raise_pre (S := B) f.hom g.hom)
    homEquiv_naturality_right := fun f g =>
      ObjectProperty.hom_ext _ (lower_post (R := A) f.hom g.hom) }

end SHIGURE.Transport.Multilinear
