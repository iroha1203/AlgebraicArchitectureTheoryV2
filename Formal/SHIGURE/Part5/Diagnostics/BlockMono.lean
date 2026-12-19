import Formal.SHIGURE.Part5.Diagnostics.BlockInclude
import Formal.SHIGURE.Part5.Diagnostics.BlockChain

/-!
# 定理16.6　退化部分複体の細チェイン複体への包含

## Implementation notes

定理16.6 の証明第 1 段で双対を取る包含を、命題16.2 の適合条件の下で構成する。
定義16.1 のコチェインと次数の向きが逆なので、`Down.chains` の順に三成分を置く。
全次数対を個別に扱うと零微分の確認が重複するため、`ChainComplex.ofHom` を用い、
短複体の二つの正方形と零対象の性質から隣接次数の可換性を示す。
-/

open CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Down

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C}

/-- 定理16.6 の `chains` の補題。三項の外では零延長の定義から零対象を得る。 -/
theorem isZero_X (S : ShortComplex C) (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    IsZero ((chains S).X i) := by
  match i with
  | 0 => exact (h₀ rfl).elim
  | 1 => exact (h₁ rfl).elim
  | 2 => exact (h₂ rfl).elim
  | .ofNat (_n + 3) => exact isZero_zero C
  | .negSucc _n => exact isZero_zero C

/-- 定理16.6 の `chains` の次数配置に従い、短複体の射の三成分を零延長する。 -/
private def component (φ : S ⟶ T) : ∀ i : ℤ, term S i ⟶ term T i
  | 0 => φ.τ₃
  | 1 => φ.τ₂
  | 2 => φ.τ₁
  | _ => 0

/-- 定理16.6 の射の延長に必要な可換性。短複体の射の二条件と零対象を始域か終域とする射の一意性を使う。 -/
private theorem component_comm (φ : S ⟶ T) :
    ∀ i : ℤ, component φ (i + 1) ≫ step T i = step S i ≫ component φ i
  | 0 => φ.comm₂₃
  | 1 => φ.comm₁₂
  | .ofNat (_n + 2) => (isZero_zero C).eq_of_src _ _
  | .negSucc _n => (isZero_zero C).eq_of_tgt _ _

/-- 定理16.6 の `chains` の射への作用。前加法圏の構造と零対象は有理加群の圏で得られる。 -/
def map (φ : S ⟶ T) : chains S ⟶ chains T :=
  ChainComplex.ofHom (term S) (step S) (step_step S) (term T) (step T) (step_step T)
    (component φ) (component_comm φ)

/-- 定理16.6 の `map` の零次成分は短複体の射の終項で決まる。 -/
theorem map_f_zero (φ : S ⟶ T) : (map φ).f 0 = φ.τ₃ := rfl

/-- 定理16.6 の `map` の一次成分は短複体の射の中項で決まる。 -/
theorem map_f_one (φ : S ⟶ T) : (map φ).f 1 = φ.τ₂ := rfl

/-- 定理16.6 の `map` の二次成分は短複体の射の初項で決まる。 -/
theorem map_f_two (φ : S ⟶ T) : (map φ).f 2 = φ.τ₁ := rfl

/-- 定理16.6 の `map` は三次数の外で零対象から出る零射になる。 -/
theorem map_f_eq_zero (φ : S ⟶ T) (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    (map φ).f i = 0 :=
  (isZero_X S i h₀ h₁ h₂).eq_of_src _ _

end Down

variable (K : Cells.{u})

/-- 定理16.6 の細セル系の三項。定義16.1 の原始微分の合成が零であることを使う。 -/
def fineShort : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (K.boundary2 ℚ)) (ModuleCat.ofHom (K.boundary1 ℚ))
    (ModuleCat.hom_ext (K.boundary1_comp_boundary2 ℚ))

/-- 定理16.6 で全細セルの出現を基底とする有理チェイン複体。 -/
abbrev fineChains := Down.chains (fineShort K)

/-- 定理16.6 の `fineChains` の一次微分を定義16.1 の端点差へ戻す。 -/
theorem fineChains_d₁ : (fineChains K).d 1 0 = ModuleCat.ofHom (K.boundary1 ℚ) :=
  Down.d₁ _

/-- 定理16.6 の `fineChains` の二次微分を定義16.1 の三辺の交代和へ戻す。 -/
theorem fineChains_d₂ : (fineChains K).d 2 1 = ModuleCat.ofHom (K.boundary2 ℚ) :=
  Down.d₂ _

variable {K} {M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の三項の包含。命題16.2 の適合条件を `i₁_l₂` の可換性に用いる。 -/
def inclusionShort : degenerate m hm ⟶ fineShort K where
  τ₁ := ModuleCat.ofHom (i₂ m)
  τ₂ := ModuleCat.ofHom (i₁ m)
  τ₃ := ModuleCat.ofHom (i₀ m)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x => (i₁_l₂ m hm x).symm)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => (i₀_l₁ m x).symm)

/-- 定理16.6 の退化部分複体の包含。命題16.2 の適合する比較から構成する。 -/
def inclusion : L m hm ⟶ fineChains K := Down.map (inclusionShort m hm)

/-- 定理16.6 の `inclusion` は零次で退化辺の端点差の像を含める。 -/
theorem inclusion_f_zero : (inclusion m hm).f 0 = ModuleCat.ofHom (i₀ m) := rfl

/-- 定理16.6 の `inclusion` は一次で垂直辺と混在面の水平成分を細辺に戻す。 -/
theorem inclusion_f_one : (inclusion m hm).f 1 = ModuleCat.ofHom (i₁ m) := rfl

/-- 定理16.6 の `inclusion` は二次で退化面の二種類の座標を細面に戻す。 -/
theorem inclusion_f_two : (inclusion m hm).f 2 = ModuleCat.ofHom (i₂ m) := rfl

/-- 定理16.6 の部分複体の各次数単射性。命題16.2 の適合条件以外の仮定は要らない。 -/
theorem inclusion_injective (i : ℤ) : Function.Injective ((inclusion m hm).f i) := by
  by_cases h₀ : i = 0
  · subst i
    exact i₀_injective m
  by_cases h₁ : i = 1
  · subst i
    exact i₁_injective m
  by_cases h₂ : i = 2
  · subst i
    exact i₂_injective m
  apply (ModuleCat.mono_iff_injective _).mp
  exact (Down.isZero_X _ i h₀ h₁ h₂).mono _

/-- 定理16.6 の部分複体の包含は各次数の単射性によりチェイン複体の圏でも単射。 -/
theorem inclusion_mono : Mono (inclusion m hm) :=
  HomologicalComplex.mono_of_mono_f _ fun i =>
    (ModuleCat.mono_iff_injective _).mpr (inclusion_injective m hm i)

end SHIGURE.Diagnostic.Image
