import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# 例15.2a　加群から単位的結合代数への自由関手

## Implementation notes

操作を持たない一つの加群 sort のモデルと単位的結合代数のモデルを ModuleCat と AlgCat で扱う。解釈の右随伴は代数構造を忘れる関手。左随伴は自由代数の線形生成元による Hom 対応で定める。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S]

/-- 例15.2a。加群の理論からの解釈で引き戻す。 -/
abbrev underlying (R : Type u) [CommRing R] : AlgCat.{u} R ⥤ ModuleCat.{u} R :=
  forget₂ _ _

/-- 例15.2a。一つの加群上のテンソル代数。 -/
abbrev tensor (M : ModuleCat.{u} R) : AlgCat.{u} R := AlgCat.of R (TensorAlgebra R M)

/-- 例15.2a。代数射を生成元に制限する全単射。 -/
def freeHom (M : ModuleCat.{u} R) (A : AlgCat.{u} R) :
    (tensor M ⟶ A) ≃ (M ⟶ (underlying R).obj A) where
  toFun f := ModuleCat.ofHom ((TensorAlgebra.lift R).symm f.hom)
  invFun g := AlgCat.ofHom (TensorAlgebra.lift R g.hom)
  left_inv f := AlgCat.hom_ext R ((TensorAlgebra.lift R).apply_symm_apply f.hom)
  right_inv g := ModuleCat.hom_ext ((TensorAlgebra.lift R (A := A)).symm_apply_apply g.hom)

/-- 例15.2a。生成元への制限が代数射の後合成を保つ。 -/
theorem free_natural (M : ModuleCat.{u} R) (A B : AlgCat.{u} R)
    (g : A ⟶ B) (f : tensor M ⟶ A) :
    freeHom M B (f ≫ g) = freeHom M A f ≫ (underlying R).map g := rfl

/-- 例15.2a の左随伴。 -/
def extend (R : Type u) [CommRing R] : ModuleCat.{u} R ⥤ AlgCat.{u} R :=
  Adjunction.leftAdjointOfEquiv (G := underlying R) (F_obj := tensor) freeHom free_natural

/-- 例15.2a。単位的結合代数への自由関手の随伴。 -/
def adj (R : Type u) [CommRing R] : extend R ⊣ underlying R :=
  Adjunction.adjunctionOfEquivLeft (G := underlying R) (F_obj := tensor) freeHom free_natural

/-- 例15.2a。単位は次数一への挿入。 -/
theorem unit_apply (M : ModuleCat.{u} R) (x : M) :
    (adj R).unit.app M x = TensorAlgebra.ι R x := rfl

end SHIGURE.Transport.Beck.Free
