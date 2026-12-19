import Formal.SHIGURE.Part5.Diagnostics.CopyTop

/-!
# 例16.23　面を複製したときの二次比較の単射性

## Implementation notes

`top_zero` で二次類の零性を辺関数の存在に帰着する。
複製の前後で辺関数は共通なので、各旧面の原像で三辺の交代和を計算すれば
同じ辺関数を使える。これにより全ての面に同時に切断を選ぶ必要がない。
-/

universe u r

namespace SHIGURE.Diagnostic.Duplicate

variable (K : Cells.{u}) {X : Type u} [Finite X] (Λ : Type r) [CommRing Λ] (π : X → K.F)

/-- 例16.23 の二次比較の単射性。定義16.1 の有限セル系と可換係数環で、
旧面を全て残すという仮定を `π` の全射性として用いる。 -/
theorem compare_injective (h : Function.Surjective π) :
    Function.Injective (compare K Λ π) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨z, rfl⟩ := top_surjective K Λ y
  rw [compare_top, top_zero] at hy
  obtain ⟨a, ha⟩ := hy
  refine (top_zero K Λ z).mpr ⟨a, ?_⟩
  funext f
  obtain ⟨x, rfl⟩ := h f
  have hx := congrFun ha x
  rw [Cells.d1_apply] at hx
  rw [Cells.d1_apply]
  exact hx

/-- 例16.23 で複製元が見えない場合の二次比較。
定義16.1 の支持で新旧の面がともに除かれ、残る面名が全単射に対応する場合に使う。 -/
theorem compare_bijective (h : Function.Bijective π) :
    Function.Bijective (compare K Λ π) := by
  refine ⟨compare_injective K Λ π h.surjective, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := top_surjective (faces K π) Λ y
  let e := Equiv.ofBijective π h
  refine ⟨topClass K Λ (z ∘ e.symm), ?_⟩
  rw [compare_top]
  exact congrArg (topClass (faces K π) Λ) (funext fun x => congrArg z (e.symm_apply_apply x))

end SHIGURE.Diagnostic.Duplicate
