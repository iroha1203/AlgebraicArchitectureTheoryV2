import Formal.SHIGURE.Part5.Spectral.TestDescent
import Formal.SHIGURE.Part5.Spectral.TestOrbit

/-!
# 定理D.8・16.32　基底付き実現スキームへの引き戻し

## Implementation notes

標準アトラスを表す正則 torsor と普遍実現のフレーム torsor の同型を使う。
これらを定義的に同一視せず、まず全支持の多項式が一致することを示してから複体を比較する。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)
open SHIGURE.SmallEtale
open scoped RootFamily
attribute [local instance] hasSheafifyModule

/-- 定理D.8 の商の標準アトラスを滑らかな試験対象として取る。 -/
def atlas : Site (basedAction P rank) :=
  ⟨⟨basedScheme P rank, regularQuotientObject (basedAction P rank)
    (𝟙 (Over.mk (basedSchemeBase P rank)))⟩, smooth_basedAtlas P rank⟩

omit [Finite L] in
/-- 定理D.8 の標準アトラス上では構成16.31 の原始式の多項式を復元する。 -/
theorem product_atlas :
    product P rank t (atlas P rank).obj = Spectral.polynomial t (basedUniversal P rank) := by
  have i := basedFrameQuotientIso P rank (universalBasedRealization P rank)
  rw [universalBasedRealization_point] at i
  exact product_of_iso P rank t (basedUniversal P rank) i

/-- 定理D.8・16.32 の商スタックへの降下複体の標準アトラスへの引き戻しは、
基底付き普遍実現で計算した構成16.31 の実際の小 étale 層複体に一致する。 -/
def atlasIso :
    ((evaluation (smooth_restrict (basedAction P rank)) (atlas P rank) Λ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (descended P rank t Λ U h) ≅
    Spectral.complex t (basedUniversal P rank) Λ U h := by
  refine descendedIso P rank t Λ U h (atlas P rank) ≪≫ eqToIso ?_
  change RootFamily.complex (basedScheme P rank).toSpecΓ
    (product P rank t (atlas P rank).obj) (product_dvd P rank t (atlas P rank).obj) Λ U h = _
  congr 1
  exact product_atlas P rank t

end SHIGURE.Diagnostic.Tests
