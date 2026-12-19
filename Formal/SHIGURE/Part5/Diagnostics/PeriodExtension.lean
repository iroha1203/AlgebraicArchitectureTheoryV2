import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 定理16.15　コホモロジー上の線形汎関数を表す双対サイクル

## Implementation notes

コホモロジー上の汎関数を `classOf` で閉元の空間へ引き戻し、包含の双対の全射性を
使ってコチェイン全体へ延長する。この方法は次元の比較を要さず、本文の証明どおり
各汎関数を表す双対サイクルを与える。
-/

universe u v

namespace SHIGURE.Diagnostic.Period

variable {Λ : Type v} [Field Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 の双対ホモロジーからの同型の全射性。本文の体と整数次数の
コチェイン複体を使う。汎関数の延長は体上で可能なので各項の有限次元性は不要。 -/
theorem flip_surjective : Function.Surjective (pairing D n).flip := by
  intro ψ
  obtain ⟨z, hz⟩ := LinearMap.dualMap_surjective_of_injective
    (Closed D n).injective_subtype (ψ.comp (classOf D n))
  have heval (x : Closed D n) : z x.val = ψ (classOf D n x) :=
    LinearMap.congr_fun hz x
  have hcycle : z ∈ Cycle D n := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro c
    let x := (D.sc' (n-1) n (n+1)).moduleCatToCycles c
    have hx : classOf D n x = 0 := (classOf_eq_zero_iff D n x).mpr ⟨c, rfl⟩
    change z x.val = 0
    rw [heval, hx, map_zero]
  refine ⟨chainClass (dualChain D) n ⟨z, hcycle⟩, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := classOf_surjective D n y
  rw [LinearMap.flip_apply, pairing_class]
  exact heval x

end SHIGURE.Diagnostic.Period
