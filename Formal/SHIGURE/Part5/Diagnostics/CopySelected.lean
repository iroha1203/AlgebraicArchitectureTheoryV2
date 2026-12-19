import Formal.SHIGURE.Part5.Diagnostics.CopyVisible
import Formal.SHIGURE.Part5.Diagnostics.CopyCoker
import Formal.SHIGURE.Part5.Diagnostics.CopySplit
import Formal.SHIGURE.Part5.Diagnostics.CopyLow

/-!
# 例16.23　支持で選んだ部分セル系の鎖とコホモロジー

## Implementation notes

§16.8 の face 単調支持・任意の部分集合 `A` と可換係数環を使う。
`visible_eq` の両辺は定義的に一致するため、面名を付け替えた別のセル系に移さず
定義16.1 の可視部分セル系の微分と比較射について述べる。
旧面の包含は常に使える。二次鎖の直和分解と余核の計算にだけ複製元の可視性を使う。
-/

open HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation

variable {K : Cells.{u}} {T : Type v} {U : Support K T}
  (hu : U.FaceMono) (g : K.F) (A : Set T) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の可視な旧面はすべて残るので、収縮の面写像は全射である。 -/
theorem project_surjective : Function.Surjective (project hu g A) :=
  (left hu g A).surjective

/-- 例16.23 の収縮を任意の支持部分集合に制限した鎖写像。 -/
abbrev visibleCollapse :
    Chain ((support U g).visible (mono hu g) A) (U.visible hu A) Λ :=
  collapse (U.visible hu A) (project hu g A) Λ

/-- 例16.23 の複製は頂点・辺とその支持を保つため、可視な低次鎖の収縮は恒等である。 -/
theorem visibleCollapse_low :
    (visibleCollapse hu g A Λ).v = LinearMap.id ∧
      (visibleCollapse hu g A Λ).e = LinearMap.id :=
  collapse_low (project hu g A) Λ

/-- 例16.23 の可視な二次鎖の基底で収縮を計算する。旧面は旧名に戻る。 -/
theorem visibleCollapse_single (y : SeenFace hu g A) (c : Λ) :
    (visibleCollapse hu g A Λ).f (single y c) = single (project hu g A y) c :=
  collapse_single (project hu g A) Λ y c

/-- 例16.23 の零次・一次比較は、旧面が全て残るので任意の支持成分で同型となる。 -/
theorem visible_low_bijective (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Function.Bijective (homologyMap (visibleCollapse hu g A Λ).pull n).hom :=
  low_bijective (U.visible hu A) (project hu g A) (project_surjective hu g A) Λ n hn

/-- 例16.23 の二次比較は、複製元の可視性にかかわらず各支持成分で単射となる。 -/
theorem visible_compare_injective :
    Function.Injective (homologyMap (visibleCollapse hu g A Λ).pull 2).hom :=
  compare_injective (U.visible hu A) Λ (project hu g A) (project_surjective hu g A)

variable (hg : ∃ t, t ∈ U.f g ∧ t ∈ A)

/-- 例16.23 の二次鎖の直和分解。複製元の可視性から新面一枚の条件を得る。 -/
def visibleSplit :
    (((support U g).visible (mono hu g) A).F →₀ Λ) ≃ₗ[Λ] ((U.visible hu A).F →₀ Λ) × Λ :=
  split (U.visible hu A) (project hu g A) (includeFace hu g A) (extra hu g A hg)
    (left hu g A) (extra_not_mem hu g A hg) (cases_extra hu g A hg) Λ

/-- 例16.23 で複製元が見えるとき、第一射影は収縮、第二射影は新面の係数である。 -/
theorem visibleSplit_apply (z : SeenFace hu g A →₀ Λ) :
    visibleSplit hu g A Λ hg z = ((visibleCollapse hu g A Λ).f z, z (extra hu g A hg)) :=
  rfl

/-- 例16.23 の可視な新面と旧面の差が直和因子の基底となる。 -/
theorem visibleSplit_symm_zero_one :
    (visibleSplit hu g A Λ hg).symm (0, 1) =
      single (extra hu g A hg) 1 - single (includeFace hu g A ⟨g, hg⟩) 1 :=
  split_symm_zero_one (U.visible hu A) (project hu g A) (includeFace hu g A)
    (extra hu g A hg) (left hu g A) (extra_not_mem hu g A hg) (cases_extra hu g A hg) Λ

/-- 例16.23 の可視部分セル系の二次微分は、複製元が見える場合の第一射影を経由する。 -/
theorem boundary2_visibleSplit (z : SeenFace hu g A →₀ Λ) :
    ((support U g).visible (mono hu g) A).boundary2 Λ z =
      (U.visible hu A).boundary2 Λ (visibleSplit hu g A Λ hg z).1 :=
  boundary2_split (U.visible hu A) (project hu g A) (includeFace hu g A)
    (extra hu g A hg) (left hu g A) (extra_not_mem hu g A hg) (cases_extra hu g A hg) Λ z

/-- 例16.23 で複製元を含む支持成分の二次比較の余核。面の分類から同型を得る。 -/
def visibleCoker :
    ((((support U g).visible (mono hu g) A).cochains Λ).homology 2 ⧸
      LinearMap.range (homologyMap (visibleCollapse hu g A Λ).pull 2).hom) ≃ₗ[Λ] Λ :=
  coker (U.visible hu A) Λ (project hu g A) (includeFace hu g A) (extra hu g A hg)
    (left hu g A) (extra_not_mem hu g A hg) (cases_extra hu g A hg)

/-- 例16.23 の余核同型は可視な新面での値から複製元での値を引く。 -/
theorem visibleCoker_top (z : SeenFace hu g A → Λ) :
    visibleCoker hu g A Λ hg
      (Submodule.Quotient.mk (topClass ((support U g).visible (mono hu g) A) Λ z)) =
        z (extra hu g A hg) - z (includeFace hu g A ⟨g, hg⟩) :=
  coker_top (U.visible hu A) Λ (project hu g A) (includeFace hu g A) (extra hu g A hg)
    (left hu g A) (extra_not_mem hu g A hg) (cases_extra hu g A hg) z

end SHIGURE.Diagnostic.Duplicate
