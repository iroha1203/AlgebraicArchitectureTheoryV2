import Formal.SHIGURE.Part5.Diagnostics.BlockSub

/-!
# 定理16.6　退化部分の零次ホモロジー

## Implementation notes

定義16.1 とは逆向きの三項を整数次数のチェイン複体として扱う。次数零では右の項が零なので、完全性を一次微分の全射性に帰着する。
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Down

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] (S : ShortComplex C)

/-- 定理16.6 のチェインの次数配置。 -/
def term : ℤ → C
  | 0 => S.X₃
  | 1 => S.X₂
  | 2 => S.X₁
  | _ => 0

/-- 定理16.6 の隣接二項の射。 -/
def step : ∀ i : ℤ, term S (i + 1) ⟶ term S i
  | 0 => S.g
  | 1 => S.f
  | _ => 0

/-- 定理16.6 の三項の関係からチェインの条件を得る。 -/
theorem step_step : ∀ i : ℤ, step S (i + 1) ≫ step S i = 0
  | 0 => S.zero
  | 1 => zero_comp
  | .ofNat (_n+2) => comp_zero
  | .negSucc _n => comp_zero

/-- 定理16.6 の三項を次数 0、1、2 に配置したチェイン複体。 -/
def chains : ChainComplex C ℤ := ChainComplex.of (term S) (step S) (step_step S)

/-- 定理16.6 の一次微分。 -/
theorem d₁ : (chains S).d 1 0 = S.g := ChainComplex.of_d (term S) (step S) (step_step S) 0

/-- 定理16.6 の二次微分。 -/
theorem d₂ : (chains S).d 2 1 = S.f := ChainComplex.of_d (term S) (step S) (step_step S) 1

/-- 定理16.6 で三項の最後の射が全射なら零次で完全。 -/
theorem exact_zero (h : Epi S.g) : (chains S).ExactAt 0 := by
  apply ((chains S).exactAt_iff' 1 0 (-1)
    ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' (show (-1 : ℤ) + 1 = 0 by decide))).mpr
  apply (ShortComplex.exact_iff_epi ((chains S).sc' 1 0 (-1)) (by
    change (chains S).d 0 (-1) = 0
    exact (isZero_zero C).eq_of_tgt _ _)).mpr
  change Epi ((chains S).d 1 0)
  rw [d₁]
  exact h

end Down

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の退化部分の三項。 -/
def degenerate : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (l₂ m)) (ModuleCat.ofHom (l₁ m))
    (ModuleCat.hom_ext (l₁_l₂ m hm))

/-- 定理16.6 の退化部分複体。 -/
abbrev L := Down.chains (degenerate m hm)

/-- 定理16.6 の H₀(L) の消滅。 -/
theorem L_homology_zero : IsZero ((L m hm).homology 0) :=
  (Down.exact_zero (degenerate m hm)
    ((ModuleCat.epi_iff_surjective _).mpr (l₁_surjective m))).isZero_homology

end SHIGURE.Diagnostic.Image
