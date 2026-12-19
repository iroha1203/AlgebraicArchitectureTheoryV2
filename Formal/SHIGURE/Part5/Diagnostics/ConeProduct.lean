import Formal.SHIGURE.Part5.Diagnostics.ConeCoordinates
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# 第16章 §16.2　加群の写像錐の元による表示

## Implementation notes

本文の対 `(y,x)` を `coordinates` と Mathlib の `ModuleCat.biprodIsoProd` の合成で読む。
対を項とする複体を別に作ると、`sequence` の短完全性をその複体へ移す比較が必要になる。
この線形同値では同じ錐の元を直接計算できる。

係数環は定義16.1 の可換環で、加群圏のアーベル圏構造は Mathlib が与える。
複体、コチェイン写像、次数および各次数の元は §16.2 の入力である。
-/

open CategoryTheory CategoryTheory.Limits CochainComplex

noncomputable section

namespace SHIGURE.Diagnostic.Cone

universe u v

variable {Λ : Type u} [CommRing Λ]
  {D E : CochainComplex (ModuleCat.{v} Λ) ℤ} (F : D ⟶ E) (i : ℤ)

/-- §16.2 の比較 `F` の錐を、終域の元と始域の一つ上の次数の元の対に移す線形同値。 -/
def prodEquiv : (mappingCone F).X i ≃ₗ[Λ] E.X i × D.X (i+1) :=
  (coordinates F i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- §16.2 の `prodEquiv` 用に、任意の二加群の標準同型を直和の射影で計算する。 -/
private theorem biprodIsoProd_apply (A B : ModuleCat.{v} Λ) (z : (A ⊞ B : ModuleCat.{v} Λ)) :
    (ModuleCat.biprodIsoProd A B).hom z =
      ((biprod.fst : A ⊞ B ⟶ A) z, (biprod.snd : A ⊞ B ⟶ B) z) := by
  apply Prod.ext
  · have h : (ModuleCat.biprodIsoProd A B).hom ≫ ModuleCat.ofHom (LinearMap.fst Λ A B) =
        biprod.fst := by
      rw [← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc]
    exact ConcreteCategory.congr_hom h z
  · have h : (ModuleCat.biprodIsoProd A B).hom ≫ ModuleCat.ofHom (LinearMap.snd Λ A B) =
        biprod.snd := by
      rw [← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc]
    exact ConcreteCategory.congr_hom h z

/-- §16.2 の任意の錐の元に対し、`prodEquiv` の各成分を `coordinates` の射影に戻す。 -/
theorem prodEquiv_apply (z : (mappingCone F).X i) :
    prodEquiv F i z = (((coordinates F i).hom ≫ biprod.fst) z,
      ((coordinates F i).hom ≫ biprod.snd) z) :=
  biprodIsoProd_apply (E.X i) (D.X (i+1)) ((coordinates F i).hom z)

/-- §16.2 の短完全列の包含を、終域の任意の元について `prodEquiv` で計算する。 -/
theorem prodEquiv_inr (y : E.X i) :
    prodEquiv F i ((mappingCone.inr F).f i y) = (y, 0) := by
  rw [prodEquiv_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← Category.assoc, ← Category.assoc, inr_f_coordinates_hom, biprod.inl_fst, biprod.inl_snd]
  rfl

/-- §16.2 の短完全列の射影は、任意の比較の錐の元から第二成分を返す。 -/
theorem proj_f_apply (z : (mappingCone F).X i) :
    (proj F).f i z = (prodEquiv F i z).2 := by
  rw [prodEquiv_apply, coordinates_hom_snd_eq_proj_f]
  rfl

/-- §16.2 の射影公式。終域とシフトした始域から取った任意の対に適用する。 -/
theorem proj_f_prodEquiv_symm (y : E.X i) (x : D.X (i+1)) :
    (proj F).f i ((prodEquiv F i).symm (y, x)) = x := by
  rw [proj_f_apply, LinearEquiv.apply_symm_apply]

/-- §16.2 の任意の比較による錐の微分を `prodEquiv` の二成分で表す。 -/
theorem prodEquiv_d (z : (mappingCone F).X i) :
    prodEquiv F (i+1) ((mappingCone F).d i (i+1) z) =
      (E.d i (i+1) (prodEquiv F i z).1 + F.f (i+1) (prodEquiv F i z).2,
        -D.d (i+1) (i+1+1) (prodEquiv F i z).2) := by
  rw [prodEquiv_apply, prodEquiv_apply]
  exact Prod.ext (ConcreteCategory.congr_hom (d_coordinates_hom_fst F i) z)
    (ConcreteCategory.congr_hom (d_coordinates_hom_snd F i) z)

/-- §16.2 の写像錐の微分公式。本文の二つの次数から取った任意の対に適用する。 -/
theorem prodEquiv_d_symm (y : E.X i) (x : D.X (i+1)) :
    prodEquiv F (i+1) ((mappingCone F).d i (i+1) ((prodEquiv F i).symm (y, x))) =
      (E.d i (i+1) y + F.f (i+1) x, -D.d (i+1) (i+1+1) x) := by
  rw [prodEquiv_d, LinearEquiv.apply_symm_apply]

end SHIGURE.Diagnostic.Cone
