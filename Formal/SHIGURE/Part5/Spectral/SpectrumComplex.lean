import Formal.SHIGURE.Part5.Spectral.SpectrumProduct
import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootStalkComplex

/-!
# 構成D.7・16.31　原始式から作る小 étale 層複体

## Implementation notes

同じ支持に同じ多項式を対応させ、構成16.8 と共通のセル複体に入力する。
支持の単調性により閉埋込みを逆向きにたどる制限が定まるので、
各点の固有値の番号付けをデータに加える必要はない。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.SmallEtale SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B T : Scheme.{u}}
    {b : B ⟶ Spec (CommRingCat.of k)} {L S : Type u} [Finite S]
    {r : L → S → sig.SortType} (t : ∀ l s, Unary k sig (r l s) (r l s))
    (E : SchemeRealization P rank b)

variable (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 構成D.7 の小 étale 層複体。支持を face に沿って包含させる条件は本文のもの。 -/
abbrev complex :=
  RootFamily.complex B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ U h

/-- 構成16.31 の二つの微分の合成は零。支持間の制限の合成と三辺の符号による。 -/
theorem d_squared : (complex t E Λ U h).d 0 1 ≫ (complex t E Λ U h).d 1 2 = 0 :=
  (complex t E Λ U h).d_comp_d 0 1 2

open scoped RootFamily
attribute [local instance] hasSheafifyModule

/-- 定理D.8 の基底変更同型。試験射の先で実現を同型に取り替える場合も含む。 -/
def changeIso (f : T ⟶ B) {F : SchemeRealization P rank (f ≫ b)}
    (i : (schemeRealizationPullback P rank b f).obj E ≅ F) :
    (((change f).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
      T.smallEtaleTopology).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex t E Λ U h) ≅ complex t F Λ U h :=
  RootFamily.changeComplexIso _ _ (polynomial_dvd t E) (polynomial_dvd t F)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (polynomial_map t E f i)
    (polynomial_monic t E) Λ U h

end SHIGURE.Diagnostic.Spectral
