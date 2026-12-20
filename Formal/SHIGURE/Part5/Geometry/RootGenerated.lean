import Formal.SHIGURE.Part5.Geometry.CellGenerated
import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProductChange

/-!
# 構成16.8・D.7　読み出しの引き戻しと生成比較

## Implementation notes

定理16.9 ではチャートの係数を直接変更する場合と、アフィンでない基底に引き戻す場合を
合わせて扱う。係数の一致を各 Source で指定すれば、支持によらず同じ多項式の比較になる。
セルに像がない場合の比較は零射なので、支持の包含は像がある場合だけに必要である。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' : Type u} [CommRing A] [CommRing A'] {B B' : Scheme.{u}}
  {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')} {S L : Type u} [Finite S] [Finite L]
  (a : L → S → A) (a' : L → S → A') (b : A →+* A') (g : B' ⟶ B)
  (w : t' ≫ Spec.map (ofHom b) = g ≫ t) (ha : ∀ l s, b (a l s) = a' l s)
  (Λ : Type u) [Ring Λ] {K : Cells.{u}} (U : Support K S) (hU : U.FaceMono)
attribute [local instance] hasSheafifyModule

local notation "F" => system t (product (linear a)) (product_dvd (linear a)) Λ
local notation "G" => system t' (product (linear a')) (product_dvd (linear a')) Λ

/-- 定理16.9 の任意の基底変更。アフィン基底 B = Spec A への任意の射 g : B' ⟶ B には
t と b を恒等射として t' に g を取れる。 -/
def changeScalarIso :
    (((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).mapHomologicalComplex (ComplexShape.up ℤ)).obj (scalarComplex t a Λ U hU) ≅
      scalarComplex t' a' Λ U hU :=
  changeComplexIso (product (linear a)) (product (linear a'))
    (product_dvd (linear a)) (product_dvd (linear a')) b g w
    (linear_map b ha) (product_monic (linear_monic a)) Λ U hU

/-- 定理16.9 の生成比較との可換性。構成16.8 の支持を持つ二つのセル系で
命題16.2 の支持整合と端点・面の条件を課し、同じ読み出しを引き戻す。 -/
theorem changeScalarIso_generated {M : Cells.{u}} (V : Support M S) (hV : V.FaceMono)
    (m : CellMap K M) (hm : m.Compatible) (hs : m.MapsSupport id U V) :
    (changeScalarIso a a' b g w ha Λ V hV).hom ≫ CellSheaf.generated G U hU V hV m hm hs =
      (((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).mapHomologicalComplex (ComplexShape.up ℤ)).map (CellSheaf.generated F U hU V hV m hm hs) ≫
        (changeScalarIso a a' b g w ha Λ U hU).hom :=
  CellSheaf.complexIso_hom_generated F G
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology)
    (changeSystemIso (product (linear a)) (product (linear a'))
      (product_dvd (linear a)) (product_dvd (linear a')) b g w
      (linear_map b ha) (product_monic (linear_monic a)) Λ)
    U hU V hV m hm hs

end SHIGURE.Diagnostic.RootFamily
