import Formal.SHIGURE.Part5.Geometry.CopyStrata
import Formal.SHIGURE.Part5.Geometry.CopyDimension

/-!
# 定理D.3　指示関数の直和による次元関数

## Implementation notes

各片のコピー数を `multiplicity` から取り、頂点交差による支持と閉路を別々に置く。
同じ値に寄与する複数のコピーもセルの直和で分かれるので、すべてに同じ一つの
式添字を使う。零関数に対する指示条件の追加は不要である。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace SHIGURE.Diagnostic.Copies

variable {A : Type} [CommRing A] {n : ℕ} (a : Fin n → A) (β : PrimeSpectrum A → ℕ)
  (Λ : Type) [Field Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 定理D.3 の各コピーで補題D.2 を適用する支持。 -/
abbrev pieces (i : Index a β) := Indicator.support (r a β i)

/-- 定理D.3 の各コピーの面単調性は頂点交差による。 -/
theorem pieces_mono (i : Index a β) : (pieces a β i).FaceMono :=
  Indicator.mono (r a β i)

/-- 定理D.3 の各コピーの読み出しを零条件と全支持に割り当てる。 -/
abbrev coefficients (i : Index a β) : Indicator.Source (r a β i) → A :=
  Indicator.read (g a β i) (h a β i)

/-- 定理D.3 の有限個の元と次元関数だけから定めた診断の茎。 -/
abbrev sumFiber :=
  fiber (pieces a β) (pieces_mono a β) (coefficients a β) Λ x

/-- 定理D.3 の一次次元の和。分割の各片で一定であれば、全幾何点で
元の次元関数を回収する。 -/
theorem finrank_sumFiber
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y) :
    Module.finrank Λ ((sumFiber a β Λ x).homology 1) = β (x (⊥ : PrimeSpectrum Ω)) := by
  rw [sumFiber, finrank_fiber, ← sum_indicator a β hb (x (⊥ : PrimeSpectrum Ω))]
  apply Finset.sum_congr rfl
  intro i _
  exact Indicator.finrank_fiber (g a β i) (h a β i) Λ x

end SHIGURE.Diagnostic.Copies
