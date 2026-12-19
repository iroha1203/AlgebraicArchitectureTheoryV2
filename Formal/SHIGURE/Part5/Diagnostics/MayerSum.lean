import Formal.SHIGURE.Part5.Diagnostics.MayerDelta
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# 定理16.24　長完全列に現れる二領域のコホモロジーの直和

## Implementation notes

式 (16.24a) の中項のコホモロジーを式 (16.24b) の直和に移す。
コサイクルの代表を選ぶと比較との両立を別に証明する必要があるため、
加法的なコホモロジー関手の `Functor.mapBiprod` を使い、自然性を両射影で確認する。
双積の保存は mathlib の `Functor.preservesFiniteBiproductsOfAdditive` から得る。

係数は定義16.1 の可換環で十分である。式 (16.24b) の整数次数を使い、
二領域の複体と比較を任意のコチェイン複体とその射に一般化する。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

namespace SHIGURE.Diagnostic.Gluing

universe r u

variable {Λ : Type r} [CommRing Λ] (A B : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 式 (16.24b) の二領域の項を、複体の直和から関手の加法性で構成する比較同型。 -/
def homologySum : (A ⊞ B).homology n ≅ A.homology n ⊞ B.homology n :=
  let H := homologyFunctor (ModuleCat.{u} Λ) (ComplexShape.up ℤ) n
  letI := preservesBinaryBiproduct_of_preservesBiproduct H A B
  H.mapBiprod A B

/-- 式 (16.24b) の `homologySum` の左成分は複体の左射影から誘導される。 -/
theorem homologySum_hom_fst : (homologySum A B n).hom ≫ biprod.fst =
    homologyMap (biprod.fst : A ⊞ B ⟶ A) n :=
  biprod.lift_fst _ _

/-- 式 (16.24b) の `homologySum` の右成分は複体の右射影から誘導される。 -/
theorem homologySum_hom_snd : (homologySum A B n).hom ≫ biprod.snd =
    homologyMap (biprod.snd : A ⊞ B ⟶ B) n :=
  biprod.lift_snd _ _

/-- 式 (16.24b) の左成分から `homologySum` の逆射へ移る射は複体の左包含から誘導される。 -/
theorem inl_homologySum_inv : biprod.inl ≫ (homologySum A B n).inv =
    homologyMap (biprod.inl : A ⟶ A ⊞ B) n :=
  biprod.inl_desc _ _

/-- 式 (16.24b) の右成分から `homologySum` の逆射へ移る射は複体の右包含から誘導される。 -/
theorem inr_homologySum_inv : biprod.inr ≫ (homologySum A B n).inv =
    homologyMap (biprod.inr : B ⟶ A ⊞ B) n :=
  biprod.inr_desc _ _

variable {A B} {A' B' : CochainComplex (ModuleCat.{u} Λ) ℤ}

/-- 定理16.24 の比較に用いる `homologySum` の自然性。二領域の比較射は任意でよい。 -/
theorem homologySum_natural (f : A ⟶ A') (g : B ⟶ B') (n : ℤ) :
    homologyMap (biprod.map f g) n ≫ (homologySum A' B' n).hom =
      (homologySum A B n).hom ≫ biprod.map (homologyMap f n) (homologyMap g n) := by
  apply biprod.hom_ext
  · rw [Category.assoc, homologySum_hom_fst, ← homologyMap_comp, biprod.map_fst,
      homologyMap_comp, Category.assoc, biprod.map_fst, ← Category.assoc, homologySum_hom_fst]
  · rw [Category.assoc, homologySum_hom_snd, ← homologyMap_comp, biprod.map_snd,
      homologyMap_comp, Category.assoc, biprod.map_snd, ← Category.assoc, homologySum_hom_snd]

end SHIGURE.Diagnostic.Gluing
