import Formal.SHIGURE.Part5.Spectral.TestRealization
import Formal.SHIGURE.Part5.Spectral.TestSmooth
import Formal.SHIGURE.Part5.Spectral.SpectrumProduct

/-!
# 定理D.8・16.32　商スタック上のスペクトル多項式

## Implementation notes

商の同変 torsor から第6章の同値で実現を得る。試験射のファイバー部分も含む関手で
係数変更の同型を得るため、試験スキームにフレームの選択を要求しない。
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

/-- 定理D.8 で商の全試験を実現の全試験に移す関手。 -/
abbrev realize : All (basedAction P rank) ⥤
    CoGrothendieck (schemeRealizationCorePseudofunctor P rank) :=
  CoGrothendieck.map (quotientToRealization P rank)

/-- 定理D.8 の試験スキーム上の係数射を含む実現。 -/
abbrev data (Y : All (basedAction P rank)) : allSchemeRealizations P rank Y.base :=
  ((realize P rank).obj Y).fiber.of

/-- 定理D.8 の商の試験射は、元の基底射に沿う実現の引き戻しの同型を与える。 -/
def dataIso {X Y : All (basedAction P rank)} (f : X ⟶ Y) :
    data P rank X ≅ (allSchemeRealizationPullback P rank f.base).obj (data P rank Y) :=
  ((realize P rank).map f).fiber.iso

/-- 定理D.8 の実現から計算した全試験の多項式。 -/
abbrev product (Y : All (basedAction P rank)) :=
  Spectral.polynomial t (unpack (data P rank Y))

/-- 定理D.8 の全試験の多項式は任意の試験射のもとで自然。 -/
theorem product_map {X Y : All (basedAction P rank)} (f : X ⟶ Y) (l : L) (V : Set S) :
    (product P rank t Y l V).map f.base.appTop.hom = product P rank t X l V :=
  RootFamily.product_map _ (fun l s =>
    factor_pullback (t l s) f.base (data P rank Y) (dataIso P rank f)) l V

/-- 定理D.8 の各支持の多項式はモニック。 -/
theorem product_monic (Y : All (basedAction P rank)) (l : L) (V : Set S) :
    (product P rank t Y l V).Monic := Spectral.polynomial_monic t _ _ _

/-- 定理D.8 の各支持の包含が与える整除。 -/
theorem product_dvd (Y : All (basedAction P rank)) (l : L) {V W : Set S} (e : V ⊆ W) :
    product P rank t Y l V ∣ product P rank t Y l W := Spectral.polynomial_dvd t _ _ e

end SHIGURE.Diagnostic.Tests
