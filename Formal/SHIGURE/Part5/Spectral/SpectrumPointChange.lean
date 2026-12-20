import Formal.SHIGURE.Part5.Spectral.SpectrumChange
import Formal.SHIGURE.Part5.Spectral.SpectrumTransfer

/-!
# 構成D.7・16.31　基底変更同型が固有値での評価を保つこと

## Implementation notes

変更後の多項式の係数環も変わるため、幾何ファイバーをもとの係数環だけで
記述する比較と、変更後の係数表示による評価とを照合する。各セルの支持に
この式を適用すると、次数ごとの射影で微分と両立する評価が得られる。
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

/-- 定理D.8・16.32 の茎と任意基底変更の整合。各支持について標準比較射の茎により
移した値は、もとの幾何点で同じ固有値に対応する値に等しい。 -/
theorem rootStalk_eigenvalues_map {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ T)
    (Λ : Type u) [Ring Λ] (l : L) (V : Set S)
    (s : stalk (x ≫ f) (direct (RootFamily.display B.toSpecΓ (polynomial t E l V)) Λ).val)
    (μ : eigenvalues t F x l V) :
    rootStalk (RootFamily.square T.toSpecΓ (polynomial t F l V)) x (spec_toChartMap x)
      (polynomial_monic t F l V) Λ (RootFamily.transfer (t := B.toSpecΓ) (t' := T.toSpecΓ) f.appTop.hom f
        (Scheme.toSpecΓ_naturality f).symm (polynomial_map t E f i l V) x Λ s)
      (Set.inclusion (values_polynomial t F x l V).symm.subset μ) =
    rootStalk (RootFamily.square B.toSpecΓ (polynomial t E l V)) (x ≫ f)
      (spec_toChartMap (x ≫ f)) (polynomial_monic t E l V) Λ s
      (Set.inclusion (values_polynomial t E (x ≫ f) l V).symm.subset
        (Set.inclusion (eigenvalues_map t E f i x l V).subset μ)) :=
  RootFamily.transfer_values f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm
    (polynomial_map t E f i l V) x (spec_toChartMap x) Λ (spec_toChartMap (x ≫ f))
    (polynomial_monic t E l V) (polynomial_monic t F l V) s
    (values_polynomial t E (x ≫ f) l V) (values_polynomial t F x l V)
    (eigenvalues_map t E f i x l V) μ

/-- 定理D.8 の茎の同型と基底変更の整合。複体の各射影で用いる固有値の
座標を、標準比較射の茎による移送の前後で比較する。 -/
theorem eigenStalkIso_change {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ T)
    (Λ : Type u) [Ring Λ] (l : L) (V : Set S)
    (s : stalk (x ≫ f) (direct (RootFamily.display B.toSpecΓ (polynomial t E l V)) Λ).val)
    (μ : eigenvalues t F x l V) :
    (eigenStalkIso t F x Λ l).hom.app (op V)
      (RootFamily.transfer f.appTop.hom f (Scheme.toSpecΓ_naturality f).symm
        (polynomial_map t E f i l V) x Λ s) μ =
      (eigenStalkIso t E (x ≫ f) Λ l).hom.app (op V) s
        (Set.inclusion (eigenvalues_map t E f i x l V).subset μ) := by
  rw [eigenStalkIso_apply, eigenStalkIso_apply, rootStalk_eigenvalues_map t E f i]

end SHIGURE.Diagnostic.Spectral
