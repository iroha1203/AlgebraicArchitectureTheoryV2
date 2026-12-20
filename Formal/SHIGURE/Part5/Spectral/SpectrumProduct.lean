import Formal.SHIGURE.Part5.Spectral.FrameUnary
import Formal.SHIGURE.Part5.Geometry.RootProductChange

/-!
# 構成D.7・16.31　原始式のスペクトル根スキーム

## Implementation notes

各 Source の型付き構文と実現から因子を計算する。支持を部分集合にとり、
同じ値の因子を取り除かずにすべて掛けることで、基底変更と face の両方向に
根代数と埋込みを保つ。点で固有値を集める操作は茎を取ってから行う。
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

/-- 構成D.7 の支持に沿う積。原始式の始域と終域は添字ごとに一致する。 -/
abbrev polynomial : L → Set S → Polynomial Γ(B, ⊤) :=
  RootFamily.product (fun l s => (t l s).factor E)

/-- 構成D.7 の各因子はモニックなので、支持に沿う積もモニック。 -/
theorem polynomial_monic (l : L) (V : Set S) : (polynomial t E l V).Monic :=
  RootFamily.product_monic (fun l s => (t l s).factor_monic E) l V

/-- 構成16.31 の空支持では、添字の有限集合の空積となる。 -/
theorem polynomial_empty (l : L) : polynomial t E l ∅ = 1 := by
  classical
  simp [polynomial, RootFamily.product_eq]

/-- 構成D.7 の face に沿う整除性は支持の包含から得られる。 -/
theorem polynomial_dvd (l : L) {V W : Set S} (e : V ⊆ W) :
    polynomial t E l V ∣ polynomial t E l W :=
  RootFamily.product_dvd _ _ e

/-- 定理D.8 の比較。任意の試験射とその先の実現の同型に沿って同じ式を用いる。 -/
theorem polynomial_map (f : T ⟶ B) {F : SchemeRealization P rank (f ≫ b)}
    (i : (schemeRealizationPullback P rank b f).obj E ≅ F) (l : L) (V : Set S) :
    (polynomial t E l V).map f.appTop.hom = polynomial t F l V :=
  RootFamily.product_map _ (fun l s => (t l s).factor_map E f i) l V

/-- 構成D.7 の有限根スキームの射影。大域切断環上のモニック商から得る。 -/
abbrev projection (l : L) (V : Set S) := RootFamily.display B.toSpecΓ (polynomial t E l V)

/-- 構成D.7 の射影の有限性。 -/
theorem finite_projection (l : L) (V : Set S) : IsFinite (projection t E l V) :=
  RootFamily.finite_display _ (polynomial_monic t E l V)

/-- 構成D.7 の支持の包含から得られる根スキームの射は閉埋込み。 -/
theorem closed_embed (l : L) {V W : Set S} (e : V ⊆ W) :
    IsClosedImmersion (RootFamily.embed B.toSpecΓ (polynomial_dvd t E l e)) :=
  RootFamily.closed_embed _ _

end SHIGURE.Diagnostic.Spectral
