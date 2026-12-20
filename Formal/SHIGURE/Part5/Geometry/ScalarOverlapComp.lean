import Formal.SHIGURE.Part5.Geometry.RootCompositionIso
import Formal.SHIGURE.Part5.Geometry.ScalarCocycle

/-!
# 付録D.2　重なりの制限とチャートからの比較

## Implementation notes

三重の重なりへの制限を、試験スキームの任意の射に沿う引き戻しとして扱う。
共通の読み出しには構造層の大域切断の引き戻しを使う。制限先で新たな読み出しを
選ぶと、元の比較との整合性に別の同定が必要になる。二段の逆像と一段の逆像は
補題D.1 の標準比較から得た合成則で比べる。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Opposite
open SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule

variable {T T' : Scheme.{u}} {R : CommRingCat.{u}} (f : T' ⟶ T) (g : T ⟶ Spec R)

/-- 付録D.2 の重なりからチャートへの射をさらに制限したときの `overlapMap`。
任意の射について大域切断の反変性を使う。 -/
theorem overlapMap_comp :
    overlapMap (f ≫ g) = f.appTop.hom.comp (overlapMap g) := rfl

variable {L S : Type u} (a : L → S → R) (c : L → S → Γ(T, ⊤))
  (e : ∀ l s, overlapMap g (a l s) = c l s)

include e in
/-- 付録D.2 の重なりでの読み出しの一致 `e` は、任意の制限で保たれる。 -/
theorem overlapMap_comp_apply (l : L) (s : S) :
    overlapMap (f ≫ g) (a l s) = f.appTop (c l s) := by
  rw [overlapMap_comp, RingHom.comp_apply, e]

variable [Finite S] (Λ : Type u) [Ring Λ]

/-- 付録D.2 の重なりをさらに制限したときの `overlapSystem` の合成則。
構成16.8 の有限な Source と重なりでの一致 `e` から、各支持の根の多項式が
二段の係数変更で一致することを `linear_map` で得る。 -/
theorem overlapSystem_comp (l : L) (V : (Set S)ᵒᵖ) :
    (backward f Λ).map ((overlapSystem g a c e Λ l).hom.app V) ≫
      (changeSystemIso _ _ (product_dvd (linear c))
        (product_dvd (linear fun l s => f.appTop (c l s)))
        f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm
        (linear_map _ (fun _ _ => rfl)) (product_monic (linear_monic c)) Λ l).hom.app V =
      (backwardComp f g Λ).hom.app
        ((system (𝟙 (Spec R)) (product (linear a)) (product_dvd (linear a)) Λ l).obj V) ≫
        (overlapSystem (f ≫ g) a (fun l s => f.appTop (c l s))
          (overlapMap_comp_apply f g a c e) Λ l).hom.app V :=
  changeSystemIso_comp _ _ _ (product_dvd (linear a)) (product_dvd (linear c))
    (product_dvd (linear fun l s => f.appTop (c l s)))
    (overlapMap g) g (overlapMap_spec g) (linear_map _ e)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (linear_map _ (fun _ _ => rfl))
    (overlapMap_spec (f ≫ g)) (linear_map _ (overlapMap_comp_apply f g a c e))
    (product_monic (linear_monic a)) (product_monic (linear_monic c)) Λ l V

/-- 付録D.2 の重なりをさらに制限したときの `overlapComplex` の合成則。
構成16.8 の有限な添字と面単調性の下で、重なりでの一致 `e` から得る
根の層の比較を微分と可換な複体の射として比較する。 -/
theorem overlapComplex_comp [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    ((backward f Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (overlapComplex g a c e Λ U h).hom ≫
      (changeComplexIso _ _ (product_dvd (linear c))
        (product_dvd (linear fun l s => f.appTop (c l s)))
        f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm
        (linear_map _ (fun _ _ => rfl)) (product_monic (linear_monic c)) Λ U h).hom =
      (CellSheaf.compIso (backward g Λ) (backward f Λ) (backward (f ≫ g) Λ)
        (backwardComp f g Λ) (scalarComplex (𝟙 (Spec R)) a Λ U h)).hom ≫
        (overlapComplex (f ≫ g) a (fun l s => f.appTop (c l s))
          (overlapMap_comp_apply f g a c e) Λ U h).hom :=
  changeComplexIso_comp _ _ _ (product_dvd (linear a)) (product_dvd (linear c))
    (product_dvd (linear fun l s => f.appTop (c l s)))
    (overlapMap g) g (overlapMap_spec g) (linear_map _ e)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (linear_map _ (fun _ _ => rfl))
    (overlapMap_spec (f ≫ g)) (linear_map _ (overlapMap_comp_apply f g a c e))
    (product_monic (linear_monic a)) (product_monic (linear_monic c)) Λ U h

end SHIGURE.Diagnostic.Scalar
