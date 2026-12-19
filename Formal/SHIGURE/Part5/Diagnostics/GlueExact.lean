import Formal.SHIGURE.Part5.Diagnostics.GlueFunctions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# 定理16.24　式 (16.24a) の次数ごとの短完全性

## Implementation notes

複体の直和を各次数で評価した加群を中項のまま保ち、線形同値で関数の対へ移す。
これにより別の短複体を作って同型を示す手間を省き、制限と差制限に対する
貼り合わせと零延長を Mathlib の `ShortComplex.ShortExact` に直接渡せる。
この議論は除法を使わず、本文の体を含む可換環係数で成り立つ。
-/

open CategoryTheory CategoryTheory.Limits

universe i u v r

namespace SHIGURE.Diagnostic.Gluing

/-- 式 (16.24a) のセルがある次数を扱う補題。支持とラベルは定義16.1 による。
`e` は中項の直和の座標、`hf` と `hg` は本文の制限と差制限の評価式、
`h` は複体の射の合成が零であることをその次数で評価した等式。 -/
theorem short_of_coordinates {I : Type i} {X : Type u} {T : Type v}
    (C : X → Set T) (A B : Set T) (D : I → Set T) (Λ : Type r) [CommRing Λ]
    {M : ModuleCat.{max u i r} Λ} (e : M ≃ₗ[Λ] Values C A D Λ × Values C B D Λ)
    {f : ModuleCat.of Λ (Values C (A ∪ B) D Λ) ⟶ M}
    {g : M ⟶ ModuleCat.of Λ (Overlap C A B D Λ)} (h : f ≫ g = 0)
    (hf : ∀ z, e (f z) = diagonal C A B D Λ z)
    (hg : ∀ z, g z = diff C A B D Λ (e z)) :
    (ShortComplex.mk f g h).ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro z hz
    obtain ⟨x, hx⟩ := (diagonal_diff_exact C A B D Λ (e z)).mp ((hg z).symm.trans hz)
    exact ⟨x, e.injective ((hf x).trans hx)⟩
  mono_f := by
    apply (ModuleCat.mono_iff_injective f).mpr
    intro x y hxy
    exact diagonal_injective C A B D Λ ((hf x).symm.trans ((congrArg e hxy).trans (hf y)))
  epi_g := by
    apply (ModuleCat.epi_iff_surjective g).mpr
    intro z
    obtain ⟨p, hp⟩ := diff_surjective C A B D Λ z
    exact ⟨e.symm p, by rw [hg, e.apply_symm_apply, hp]⟩

/-- 式 (16.24a) の残りの次数を扱う補題。定義16.1 の複体が次数 0, 1, 2 の外で
零となることを両端と中項の直和に適用して三つの零対象を得る。 -/
theorem short_of_isZero {Λ : Type r} [CommRing Λ] (S : ShortComplex (ModuleCat.{u} Λ))
    (h₁ : IsZero S.X₁) (h₂ : IsZero S.X₂) (h₃ : IsZero S.X₃) : S.ShortExact where
  exact := S.exact_of_isZero_X₂ h₂
  mono_f := h₁.mono S.f
  epi_g := h₃.epi S.g

end SHIGURE.Diagnostic.Gluing
