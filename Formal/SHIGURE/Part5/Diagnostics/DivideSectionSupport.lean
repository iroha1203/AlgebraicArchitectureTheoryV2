import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.DivideSection
import Formal.SHIGURE.Part5.Diagnostics.DivideSupport

/-!
# 定理16.22　辺分割の鎖写像 s と支持

## Implementation notes

§16.8 の基底公式で、入力セルの支持を含まない出力セルでは各項の係数が零になる。
この向きで調べると、同じ面に分割辺が何度現れても各位置を独立に扱え、
係数環の標数や符号による相殺を調べずに済む。
-/

open Finsupp (single_eq_of_ne)
universe u v w

namespace SHIGURE.Diagnostic.Deformation.Division
variable {K : Cells.{u}} {T : Type v} (e : K.E) (Λ : Type w) [CommRing Λ] (U : Support K T)

/-- 定理16.22 の追加面の係数に対する補題。定義16.1 の当該位置での face 包含と
§16.8 の追加面の支持等式から、元の面の支持を含まない出力への寄与は零となる。 -/
private theorem extra_apply_eq_zero (g : K.F) (y : (cells (K := K) e).F)
    (hy : ¬ U.f g ⊆ (support e U).f y) (i : Fin 3) (hi : U.f g ⊆ U.e (side K g i)) :
    extra e Λ g i y = 0 := by
  by_cases h : side K g i = e
  · rw [extra_of_eq e Λ g i h]
    apply single_eq_of_ne
    rintro rfl
    rw [h] at hi
    exact hy hi
  · rw [extra_of_ne e Λ g i h]
    rfl

/-- 定理16.22 の辺分割で鎖写像 `s` を任意の支持部分集合へ制限するための補題。
§16.8 のセル系と分割辺、任意の可換係数環を用い、定義16.1 の face 単調性を
分割辺の始点と各面の三辺に適用する。 -/
theorem s_supported (hu : U.FaceMono) :
    (s (K := K) e Λ).Supported U (support e U) where
  v := keeps_of_single _ _ _ some (s_v (K := K) e Λ) (fun _ => Set.Subset.rfl)
  e := by
    intro x y h
    rw [s_e] at h
    by_contra hy
    apply h
    by_cases hx : x = e
    · subst x
      have hc : y ≠ none := by
        rintro rfl
        exact hy (hu.src e)
      have hb : y ≠ some none := by
        rintro rfl
        exact hy Set.Subset.rfl
      rw [dif_pos rfl, Finsupp.add_apply, single_eq_of_ne hc, single_eq_of_ne hb, add_zero]
    · rw [dif_neg hx]
      apply single_eq_of_ne
      rintro rfl
      exact hy Set.Subset.rfl
  f := by
    intro g y h
    by_contra hy
    apply h
    have hc : y ≠ .inl g := by
      rintro rfl
      exact hy Set.Subset.rfl
    have hz := extra_apply_eq_zero e Λ U g y hy
    rw [s_f, Finsupp.add_apply, single_eq_of_ne hc, Finsupp.add_apply, Finsupp.sub_apply,
      hz 0 (hu.first g), hz 1 (hu.middle g), hz 2 (hu.last g), sub_zero, add_zero, add_zero]

end SHIGURE.Diagnostic.Deformation.Division
