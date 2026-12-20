import Formal.SHIGURE.Part4.Ariadne.CompareAllCriterion
import Formal.SHIGURE.Part5.Arithmetic.ReflectionImage
import Formal.SHIGURE.Part5.Arithmetic.RepairRead

/-!
# 第16章 §16.7・定理16.29　全欠陥での修復と再同定の回復

## Implementation notes

定理11.22 の次数 2 の単射性を、定理16.29 の核の対 `(z,b)` で判定する。
指定欠陥一つの検査では全閉元にわたる必要性を示せないので、`readAt` の
全射性で閉元と比較先の原始元の両方を零延長へ戻す。核の条件の照合では
`readAt_map` と `readAt_d` を逆向きに使い、自然数次数の式を零延長の式に戻す。
-/

open CategoryTheory HomologicalComplex SHIGURE.Exhaustion
open SHIGURE.IntegerRegulator.Reflection

universe u
namespace SHIGURE.Ariadne.Integral

variable {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D)

-- 定理16.29 の block と同じ積・部分加群の整数作用を使う。
attribute [local instance high] Prod.instModule Submodule.module

/-- 定理16.29 の `block` の核の座標表示。定理11.22 の比較と、
構成16.28 で検査する次数 2 と次数 1 の任意の対を取る。 -/
private theorem mem_block_iff (z : (regrade.obj C).X 2) (b : (regrade.obj D).X 1) :
    (z, b) ∈ (block (regrade.map F) 2).ker ↔
      C.d 2 3 (readAt C 2 z) = 0 ∧ D.d 1 2 (readAt D 1 b) = F.f 2 (readAt C 2 z) := by
  rw [mem_ker_block, ← readAt_d C 2 3, ← readAt_d D 1 2, ← readAt_map F 2,
    (readAt C 3).map_eq_zero_iff, (readAt D 2).injective.eq_iff]
  exact and_congr Iff.rfl eq_comm

/-- 定理16.29 の `obstruction` の零性判定。定理11.22 の比較から作った
核の各元について、次数 1 の原始元を `readAt` で両方向へ運ぶ。 -/
private theorem obstruction_zero_iff (p : (block (regrade.map F) 2).ker) :
    obstruction (regrade.map F) 2 p = 0 ↔
      ∃ a : C.X 1, C.d 1 2 a = readAt C 2 p.val.1 := by
  rw [obstruction_apply, Diagnostic.classOf_eq_zero_iff, first_val]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨readAt C 1 a, (readAt_d C 1 2 a).symm.trans (congrArg (readAt C 2) ha)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := (readAt C 1).surjective a
    exact ⟨x, (readAt C 2).injective ((readAt_d C 1 2 x).trans ha)⟩

/-- 定理11.22 の次数 2 の条件と定理16.29 の条件 1 を結ぶ API。
本文の非負次数の任意の比較を取り、零延長は `regrade.map` から得る。 -/
theorem mono_two_iff_reflects :
    Mono (homologyMap F 2) ↔ Reflects (regrade.map F) 2 := by
  rw [AddCommGrpCat.mono_iff_injective, reflects_iff_obstruction]
  refine (Recovery.injective_iff F 1).trans ?_
  constructor
  · intro h
    apply LinearMap.ext
    intro p
    obtain ⟨hz, hb⟩ := (mem_block_iff F p.val.1 p.val.2).mp p.property
    apply (obstruction_zero_iff F p).mpr
    exact h ⟨readAt C 2 p.val.1, hz⟩ ⟨readAt D 1 p.val.2, hb⟩
  · rintro h z ⟨b, hb⟩
    obtain ⟨x, hx⟩ := (readAt C 2).surjective z.val
    obtain ⟨y, hy⟩ := (readAt D 1).surjective b
    have hp : (x, y) ∈ (block (regrade.map F) 2).ker := by
      rw [mem_block_iff, hx, hy]
      exact ⟨z.property, hb⟩
    rw [← hx]
    exact (obstruction_zero_iff F ⟨(x, y), hp⟩).mp (DFunLike.congr_fun h _)

/-- §16.7・定理16.29 の次数 2 への適用。定理11.22 の任意の比較について、
全閉欠陥で修復と再同定を回復する条件を、低次数の同型と同じ比較の
零性反映で特徴づける。 -/
theorem compare_all_iff :
    (∀ δ : C.X 2, C.d 2 3 δ = 0 → (Recovery.compare F δ).IsEquivalence) ↔
      IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Reflects (regrade.map F) 2 := by
  rw [Recovery.criterion, mono_two_iff_reflects]

end SHIGURE.Ariadne.Integral
