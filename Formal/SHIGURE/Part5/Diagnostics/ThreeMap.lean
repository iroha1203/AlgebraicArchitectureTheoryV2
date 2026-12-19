import Formal.SHIGURE.Part5.Diagnostics.Three

/-!
# 定義16.1　三項の複体の零延長と射

## Implementation notes

定義16.1 で次数 0、1、2 以外を零とする操作を、命題16.2 の比較にも使う。
診断係数加群の圏に備わる零射と零対象だけを使って任意の同様の圏で構成する。
全ての次数対に対する可換性を個別に調べると零微分の場合分けが重複するため、
`CochainComplex.ofHom` で隣接次数の正方形から射を作る。零対象から出る射の
一意性により、射の等式を三成分の等式に帰着できる。
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace SHIGURE.Diagnostic.Three

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  (A : ShortComplex C)

/-- 定義16.1 の `complex` の零次項。セル系では頂点関数の加群に当たる。 -/
theorem X_zero : (complex A).X 0 = A.X₁ := rfl

/-- 定義16.1 の `complex` の一次項。セル系では辺関数の加群に当たる。 -/
theorem X_one : (complex A).X 1 = A.X₂ := rfl

/-- 定義16.1 の `complex` の二次項。セル系では面関数の加群に当たる。 -/
theorem X_two : (complex A).X 2 = A.X₃ := rfl

/-- 定義16.1 で指定した三次数以外では `complex` の項は零対象である。 -/
theorem isZero_X (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    IsZero ((complex A).X i) := by
  match i with
  | 0 => exact (h₀ rfl).elim
  | 1 => exact (h₁ rfl).elim
  | 2 => exact (h₂ rfl).elim
  | .ofNat (_n + 3) => exact isZero_zero C
  | .negSucc _n => exact isZero_zero C

variable {A} {B D : ShortComplex C}

/-- 定義16.1 の `complex` から出る射の外延性。定義域の三次数だけで判定できる。 -/
theorem hom_ext {Y : CochainComplex C ℤ} {f g : complex A ⟶ Y}
    (h₀ : f.f 0 = g.f 0) (h₁ : f.f 1 = g.f 1) (h₂ : f.f 2 = g.f 2) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi₀ : i = 0
  · exact hi₀.symm ▸ h₀
  by_cases hi₁ : i = 1
  · exact hi₁.symm ▸ h₁
  by_cases hi₂ : i = 2
  · exact hi₂.symm ▸ h₂
  exact (isZero_X A i hi₀ hi₁ hi₂).eq_of_src _ _

/-- 定義16.1 の零延長に沿い、短複体の射の三成分を対応する次数に置く。 -/
private def component (φ : A ⟶ B) : ∀ i : ℤ, term A i ⟶ term B i
  | 0 => φ.τ₁
  | 1 => φ.τ₂
  | 2 => φ.τ₃
  | _ => 0

/-- 定義16.1 の隣接微分との可換性は短複体の射の二条件と零対象の性質から従う。 -/
private theorem component_comm (φ : A ⟶ B) :
    ∀ i : ℤ, component φ i ≫ step B i = step A i ≫ component φ (i + 1)
  | 0 => φ.comm₁₂
  | 1 => φ.comm₂₃
  | .ofNat (_n + 2) => (isZero_zero C).eq_of_tgt _ _
  | .negSucc _n => (isZero_zero C).eq_of_src _ _

/-- 定義16.1 の零延長が短複体の射から誘導するコチェイン写像。 -/
def map (φ : A ⟶ B) : complex A ⟶ complex B :=
  CochainComplex.ofHom (term A) (step A) (step_step A) (term B) (step B) (step_step B)
    (component φ) (component_comm φ)

/-- 定義16.1 の `map` の零次成分は与えた短複体の第一成分。 -/
theorem map_f_zero (φ : A ⟶ B) : (map φ).f 0 = φ.τ₁ := rfl

/-- 定義16.1 の `map` の一次成分は与えた短複体の第二成分。 -/
theorem map_f_one (φ : A ⟶ B) : (map φ).f 1 = φ.τ₂ := rfl

/-- 定義16.1 の `map` の二次成分は与えた短複体の第三成分。 -/
theorem map_f_two (φ : A ⟶ B) : (map φ).f 2 = φ.τ₃ := rfl

/-- 定義16.1 の三次数以外では `map` の成分は零射になる。 -/
theorem map_f_eq_zero (φ : A ⟶ B) (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    (map φ).f i = 0 :=
  (isZero_X A i h₀ h₁ h₂).eq_of_src _ _

/-- 定義16.1 の零延長は任意の短複体の恒等射を保つ。 -/
theorem map_id (A : ShortComplex C) : map (𝟙 A) = 𝟙 (complex A) :=
  hom_ext rfl rfl rfl

/-- 定義16.1 の零延長は短複体の射の合成を保つ。命題16.2 の比較に使う。 -/
theorem map_comp (φ : A ⟶ B) (ψ : B ⟶ D) : map (φ ≫ ψ) = map φ ≫ map ψ :=
  hom_ext rfl rfl rfl

/-- 定義16.1 の零延長は短複体間の零射を保つ。 -/
theorem map_zero (A B : ShortComplex C) : map (0 : A ⟶ B) = 0 :=
  hom_ext rfl rfl rfl

/-- 定義16.1 の零延長関手。射影の簡約は `complex` と `map` への一方向に限る。 -/
@[simps obj map]
def functor : ShortComplex C ⥤ CochainComplex C ℤ where
  obj := complex
  map := map
  map_id := map_id
  map_comp := map_comp

/-- 定義16.1 の `map_zero` を零射を保つ関手の API に渡す。 -/
instance preservesZero : (functor (C := C)).PreservesZeroMorphisms where
  map_zero := map_zero

end SHIGURE.Diagnostic.Three
