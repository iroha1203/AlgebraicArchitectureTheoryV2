import Formal.SHIGURE.Part5.Geometry.EtaleAdditive
import Formal.SHIGURE.Part5.Geometry.CellChange
import Formal.SHIGURE.Part5.Geometry.RootSystemChange

/-!
# 構成16.8・D.7　根の層複体の基底変更

## Implementation notes

各支持における比較を有限直和に移し、そこで微分との可換性を使う。
逆像は étale 層の随伴によるものをそのまま用いる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' : Type u} [CommRing A] [CommRing A'] {B B' : Scheme.{u}}
  {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')} {S L : Type u}
  (P : L → Set S → A[X]) (P' : L → Set S → A'[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W)
  (d' : ∀ l, ∀ {V W : Set S}, V ⊆ W → P' l V ∣ P' l W)
  (b : A →+* A') (g : B' ⟶ B) (w : t' ≫ Spec.map (ofHom b) = g ≫ t)
  (m : ∀ l V, (P l V).map b = P' l V) (hp : ∀ l V, (P l V).Monic) (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理16.9・D.8 の基底変更。多項式のモニック性と係数変更による一致から
小 étale site の逆像での複体の同型を得る。 -/
def changeComplexIso :
    (((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
      B'.smallEtaleTopology).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex t P d Λ U h) ≅ complex t' P' d' Λ U h :=
  CellSheaf.complexIso (system t P d Λ) (system t' P' d' Λ)
    ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology B'.smallEtaleTopology)
    (changeSystemIso P P' d d' b g w m hp Λ) U h

/-- 定理16.9 の頂点成分は補題D.1 の標準比較射と一致する。 -/
theorem changeComplexIso_zero (i : K.V) (l : L) :
    (changeComplexIso P P' d d' b g w m hp Λ U h).hom.f 0 ≫
      CellSheaf.proj (system t' P' d' Λ) U.v i l =
      ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        B'.smallEtaleTopology).map (CellSheaf.proj (system t P d Λ) U.v i l) ≫
      compare (transition_isPullback b g w (m l (U.v i))) Λ :=
  CellSheaf.complexIso_hom_f_zero_proj (system t P d Λ) (system t' P' d' Λ)
    ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology B'.smallEtaleTopology)
    (changeSystemIso P P' d d' b g w m hp Λ) U h i l

/-- 定理16.9 の辺成分は補題D.1 の標準比較射と一致する。 -/
theorem changeComplexIso_one (i : K.E) (l : L) :
    (changeComplexIso P P' d d' b g w m hp Λ U h).hom.f 1 ≫
      CellSheaf.proj (system t' P' d' Λ) U.e i l =
      ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        B'.smallEtaleTopology).map (CellSheaf.proj (system t P d Λ) U.e i l) ≫
      compare (transition_isPullback b g w (m l (U.e i))) Λ :=
  CellSheaf.complexIso_hom_f_one_proj (system t P d Λ) (system t' P' d' Λ)
    ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology B'.smallEtaleTopology)
    (changeSystemIso P P' d d' b g w m hp Λ) U h i l

/-- 定理16.9 の面成分は補題D.1 の標準比較射と一致する。 -/
theorem changeComplexIso_two (i : K.F) (l : L) :
    (changeComplexIso P P' d d' b g w m hp Λ U h).hom.f 2 ≫
      CellSheaf.proj (system t' P' d' Λ) U.f i l =
      ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        B'.smallEtaleTopology).map (CellSheaf.proj (system t P d Λ) U.f i l) ≫
      compare (transition_isPullback b g w (m l (U.f i))) Λ :=
  CellSheaf.complexIso_hom_f_two_proj (system t P d Λ) (system t' P' d' Λ)
    ((change g).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology B'.smallEtaleTopology)
    (changeSystemIso P P' d d' b g w m hp Λ) U h i l

end SHIGURE.Diagnostic.RootFamily
