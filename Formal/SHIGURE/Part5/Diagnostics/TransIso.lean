import Formal.SHIGURE.Part5.Diagnostics.TransCompare

/-!
# 定理16.6　一次比較の同型判定と順像係数複体の同型

## Implementation notes

五項完全列が与える `b` の単射性と全射条件を使い、余核の次元計算を経ずに
合成 `T = b ∘ a` の全単射性を判定する。構成16.5 の η は各粗セルの値を
その上の全成分へ引き戻す。各成分集合が一点のとき、この引き戻しの全単射性を
三次数で共通に証明し、複体の逆射は mathlib の各次数での同型判定から得る。
-/

open CategoryTheory

universe u

namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の同型必要十分条件。命題16.2 の適合条件を満たす粗細セル比較に対し、
構成16.5 の有理係数の分解と五項完全列を用いる。 -/
theorem T_bijective_iff :
    Function.Bijective (T m hm) ↔ Function.Bijective (a m hm) ∧ Function.Injective (τ m hm) := by
  rw [T_eq, LinearMap.coe_comp, ← b_surjective_iff_τ_injective]
  have hb := b_injective m hm
  constructor
  · intro h
    exact ⟨⟨h.1.of_comp, h.2.of_comp_left hb⟩, h.2.of_comp⟩
  · rintro ⟨ha, hs⟩
    exact ⟨hb.comp ha.1, hs.comp ha.2⟩

/-- 定理16.6 末尾の一点条件を構成16.5 の η の各次数に適用する補題。
各添字上に点が存在すれば値を回収でき、一意なら任意の関数がこの形になる。 -/
private theorem pull_fst_bijective {I : Type u} {B : I → Type u}
    (h : ∀ i, Nonempty (B i) ∧ Subsingleton (B i))
    (f : (I → ℚ) → (Sigma B → ℚ)) (hf : ∀ x a, f x a = x a.1) :
    Function.Bijective f := by
  have hp : Function.Bijective (Sigma.fst : Sigma B → I) := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ (rfl : i = j)
      exact congrArg (Sigma.mk i) ((h i).2.elim x y)
    · exact fun i => ⟨⟨i, Classical.choice (h i).1⟩, rfl⟩
  have he : f = fun x => x ∘ Sigma.fst := funext fun x => funext (hf x)
  rw [he]
  exact hp.comp_right

/-- 定理16.6 末尾の十分条件のうち η の複体同型。命題16.2 の適合条件に加え、
Φ と Γ の非空連結性を連結成分集合が一点であることとして、Ψ の一点条件を
持ち上げの存在と一意性として用いる。局所一次コホモロジーの消滅は不要。 -/
theorem eta_iso
    (hφ : ∀ c, Nonempty (Component (phi m hm c)) ∧ Subsingleton (Component (phi m hm c)))
    (hγ : ∀ e, Nonempty (Component (gamma m hm e)) ∧ Subsingleton (Component (gamma m hm e)))
    (hψ : ∀ f, Nonempty (Psi m f) ∧ Subsingleton (Psi m f)) :
    IsIso (eta m hm) := by
  suffices ∀ i, IsIso ((eta m hm).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases h₀ : i = 0
  · subst i
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (pull_fst_bijective hφ _ (eta_zero m hm))
  by_cases h₁ : i = 1
  · subst i
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (pull_fst_bijective hγ _ (eta_one m hm))
  by_cases h₂ : i = 2
  · subst i
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (pull_fst_bijective hψ _ (eta_two m hm))
  exact ⟨⟨0, (Three.isZero_X (M.short ℚ) i h₀ h₁ h₂).eq_of_src _ _,
    (Three.isZero_X ((middle m hm).short ℚ) i h₀ h₁ h₂).eq_of_src _ _⟩⟩

end SHIGURE.Diagnostic.Image
