import Formal.SHIGURE.Part5.Diagnostics.MayerArea

/-!
# 命題16.10　二値合流で一次コホモロジーを保つ条件

## Implementation notes

定義16.1 の支持とラベルを固定し、二つの値の逆像を領域 `A`, `B` に取る。
`Area.meet` は同じセルを両領域で選ぶので、異なる値の逆像が互いに素でも
交差の項を保持する。定理16.24 の `Area.short` とその長完全列を使い、
合流前後の比較を和集合からの制限で与える。実現間の特殊化射は仮定しない。
-/

open CategoryTheory

namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells} {T I : Type*} (P : Area K T I) (Λ : Type*) [CommRing Λ] (A B : Set T)

/-- 命題16.10 の単射判定を支える補題。定義16.1 の係数環と二つの可視ブロックに
定理16.24 の `exact_sequence` を適用し、連結射の消滅を介して判定する。 -/
private theorem injective_toLocal_succ_iff_surjective_toMeet (n : ℤ) :
    Function.Injective (P.toLocal Λ A B (n + 1)).hom ↔
      Function.Surjective (P.toMeet Λ A B n).hom := by
  obtain ⟨_, hρ, hr⟩ := P.exact_sequence Λ A B n
  rw [← LinearMap.ker_eq_bot, hr.linearMap_ker_eq, LinearMap.range_eq_bot,
    ← LinearMap.range_eq_top, ← hρ.linearMap_ker_eq, LinearMap.ker_eq_top]

/-- 命題16.10 の単射判定。定義16.1 の係数環と二つの可視ブロックについて、
交差への次数 0 の差制限から一次制限の核の消滅を判定する。 -/
theorem injective_toLocal_one_iff_surjective_toMeet_zero :
    Function.Injective (P.toLocal Λ A B 1).hom ↔
      Function.Surjective (P.toMeet Λ A B 0).hom := by
  simpa only [zero_add] using P.injective_toLocal_succ_iff_surjective_toMeet Λ A B 0

/-- 命題16.10 の全射判定。定義16.1 の係数環と二つの可視ブロックについて、
次数 1 の `exact_sequence` から差制限の核を計算する。 -/
theorem surjective_toLocal_one_iff_toMeet_one_eq_zero :
    Function.Surjective (P.toLocal Λ A B 1).hom ↔ P.toMeet Λ A B 1 = 0 := by
  rw [← LinearMap.range_eq_top, ← (P.exact_sequence Λ A B 1).1.linearMap_ker_eq,
    LinearMap.ker_eq_top, ← ModuleCat.hom_injective.eq_iff, ModuleCat.hom_zero]

/-- 命題16.10 の主定理。定義16.1 の任意の診断係数環で、二値合流後の
和集合から合流前の二ブロックへの一次制限が同型になる必要十分条件。 -/
theorem isIso_toLocal_one_iff :
    IsIso (P.toLocal Λ A B 1) ↔
      Function.Surjective (P.toMeet Λ A B 0).hom ∧ P.toMeet Λ A B 1 = 0 :=
  (ConcreteCategory.isIso_iff_bijective _).trans
    (and_congr (P.injective_toLocal_one_iff_surjective_toMeet_zero Λ A B)
      (P.surjective_toLocal_one_iff_toMeet_one_eq_zero Λ A B))

end SHIGURE.Diagnostic.Gluing.Area
