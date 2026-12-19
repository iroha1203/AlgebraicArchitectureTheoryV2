import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# 定理16.29　指定比較の核と零性反映の基底判定

## Implementation notes

定義16.1 の可換環上で、閉元の類の全射性と比較に関する自然性を使い、
元の複体のコホモロジーで像を計算する。比較先での原始元は対の第二座標に保持する。
核の基底を使うのは条件1から条件2への移行とその逆だけであり、
基底を選べない環でも像の同定が使える。整数基底を与えれば本文の判定になる。
-/

open CategoryTheory HomologicalComplex

universe u v w
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic

variable {R : Type v} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (F : C ⟶ D) (n : ℤ)

/-- 定理16.29 の証明中の像の同定。指定比較 `F` と次数 `n` は本文の入力であり、
比較の核の各類には `classOf_surjective` で代表を取る。 -/
theorem range_obstruction :
    LinearMap.range (obstruction F n) = LinearMap.ker (homologyMap F n).hom := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨p, rfl⟩
    rw [obstruction_apply]
    change homologyMap F n (classOf C n (first F n p)) = 0
    rw [homologyMap_classOf, classOf_eq_zero_iff, mapCocycle_val, first_val]
    exact ⟨p.val.2, ((mem_ker_block F n p.val).mp p.property).2.symm⟩
  · obtain ⟨z, rfl⟩ := classOf_surjective C n x
    change homologyMap F n (classOf C n z) = 0 → _
    rw [homologyMap_classOf, classOf_eq_zero_iff, mapCocycle_val]
    rintro ⟨b, hb⟩
    exact ⟨⟨(z.val, b), (mem_ker_block F n _).mpr ⟨z.property, hb.symm⟩⟩, rfl⟩

/-- 定理16.29 の条件1を `obstruction` の零性へ移す API。
本文の比較と次数だけを取り、全コホモロジー類への量化は閉元の代表から得る。 -/
theorem reflects_iff_obstruction :
    Reflects F n ↔ obstruction F n = 0 := by
  rw [← LinearMap.range_eq_bot, range_obstruction, LinearMap.ker_eq_bot']
  constructor
  · intro h x
    obtain ⟨z, rfl⟩ := classOf_surjective C n x
    exact h z
  · exact fun h z => h (classOf C n z)

/-- 定理16.29 の条件1と条件2の同値。比較と次数に加え、本文で指定する
行列の核の基底 `b` を使う。基底上の判定からの復元には線形性だけで足りる。 -/
theorem reflects_iff_basis {I : Type w} (b : Module.Basis I R (block F n).ker) :
    Reflects F n ↔ ∀ j, (b j).val.1 ∈ LinearMap.range (C.d (n-1) n).hom := by
  rw [reflects_iff_obstruction]
  have test (j : I) :
      obstruction F n (b j) = 0 ↔ (b j).val.1 ∈ LinearMap.range (C.d (n-1) n).hom := by
    rw [obstruction_apply, classOf_eq_zero_iff, first_val]
  constructor
  · intro h j
    exact (test j).mp (DFunLike.congr_fun h (b j))
  · intro h
    exact b.ext fun j => (test j).mpr (h j)

end SHIGURE.IntegerRegulator.Reflection
