import Formal.SHIGURE.Part5.Spectral.SpectrumStalk

/-!
# 構成D.7・16.31　試験射による固有値の比較

## Implementation notes

両側を根集合で表し、固有値の番号を選ばずに比較する。複体の基底変更の
各成分は補題D.6 の標準比較に射影する。これにより直和に別の自己同型を
挿入することなく同じ固有値での関数の値を追える。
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
    (f : T ⟶ B) {F : SchemeRealization P rank (f ≫ b)}
    (i : (schemeRealizationPullback P rank b f).obj E ≅ F)
open scoped RootFamily
attribute [local instance] hasSheafifyModule

include i in
/-- 定理D.8 の任意の試験射で、同じ体値点における相異なる固有値が一致する。 -/
theorem eigenvalues_map {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ T) (l : L) (V : Set S) :
    eigenvalues t F x l V = eigenvalues t E (x ≫ f) l V := by
  rw [← values_polynomial, ← values_polynomial, ← polynomial_map t E f i, values_map]
  rfl

/-- 定理D.8 の各支持の根スキームの引き戻し。係数の等式は実現の比較から得る。 -/
theorem pullback_square (l : L) (V : Set S) :
    IsPullback (RootFamily.transition f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm
      (polynomial_map t E f i l V)) (projection t F l V) (projection t E l V) f :=
  RootFamily.transition_isPullback _ _ _ _

variable (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理D.8 の頂点成分は補題D.6 の標準比較射。 -/
theorem changeIso_zero (a : K.V) (l : L) :
    (changeIso t E Λ U h f i).hom.f 0 ≫
      CellSheaf.proj (RootFamily.system T.toSpecΓ (polynomial t F) (polynomial_dvd t F) Λ)
        U.v a l =
      ((change f).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        T.smallEtaleTopology).map (CellSheaf.proj
          (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.v a l) ≫
      SmallEtale.compare (pullback_square t E f i l (U.v a)) Λ :=
  RootFamily.changeComplexIso_zero _ _ (polynomial_dvd t E) (polynomial_dvd t F)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (polynomial_map t E f i)
    (polynomial_monic t E) Λ U h a l

/-- 定理D.8 の辺成分は補題D.6 の標準比較射。 -/
theorem changeIso_one (a : K.E) (l : L) :
    (changeIso t E Λ U h f i).hom.f 1 ≫
      CellSheaf.proj (RootFamily.system T.toSpecΓ (polynomial t F) (polynomial_dvd t F) Λ)
        U.e a l =
      ((change f).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        T.smallEtaleTopology).map (CellSheaf.proj
          (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.e a l) ≫
      SmallEtale.compare (pullback_square t E f i l (U.e a)) Λ :=
  RootFamily.changeComplexIso_one _ _ (polynomial_dvd t E) (polynomial_dvd t F)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (polynomial_map t E f i)
    (polynomial_monic t E) Λ U h a l

/-- 定理D.8 の面成分は補題D.6 の標準比較射。 -/
theorem changeIso_two (a : K.F) (l : L) :
    (changeIso t E Λ U h f i).hom.f 2 ≫
      CellSheaf.proj (RootFamily.system T.toSpecΓ (polynomial t F) (polynomial_dvd t F) Λ)
        U.f a l =
      ((change f).sheafPullback (ModuleCat.{u+1} Λ) B.smallEtaleTopology
        T.smallEtaleTopology).map (CellSheaf.proj
          (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.f a l) ≫
      SmallEtale.compare (pullback_square t E f i l (U.f a)) Λ :=
  RootFamily.changeComplexIso_two _ _ (polynomial_dvd t E) (polynomial_dvd t F)
    f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm (polynomial_map t E f i)
    (polynomial_monic t E) Λ U h a l

end SHIGURE.Diagnostic.Spectral
