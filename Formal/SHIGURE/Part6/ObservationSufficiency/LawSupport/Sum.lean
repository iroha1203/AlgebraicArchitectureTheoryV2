import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Cycle
import Formal.SHIGURE.Part5.Geometry.JumpIntegral

/-!
# 定理20.14　巡回群の累積和による部分原始元

## Implementation notes

例16.11・補題D.2 の累積和を有限順序数と巡回群の環同値で運ぶ。
欠けた添字があれば一周和の補正に使える。これで道側と閉路の真部分集合を
同時に扱い、係数体の標数の条件を増やさずに済む。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
variable {k : ℕ} {Λ : Type r} [CommRing Λ]

/-- 定理20.14 の周期の消滅に使う巡回和の相殺。 -/
theorem sum_differences (x : C k → Λ) : ∑ i, (x (i + 1) - x i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : C k)) x

/-- 定理20.14 の部分和による頂点原始元。全ての添字が使われるときだけ周期の零性を要する。 -/
theorem primitive_sum (p : C k → Prop) (z : C k → Λ)
    (h : (∀ i, p i) → ∑ i, z i = 0) :
    ∃ x : C k → Λ, ∀ i, p i → x (i + 1) - x i = z i := by
  let e := ZMod.finEquiv (size k)
  obtain ⟨x, hx⟩ := (Jump.exists_primitive_iff (fun j => p (e j))
    (fun j => z (e j.val))).mpr (by
      intro hp
      have ha : ∀ i, p i := fun i => by
        obtain ⟨j, rfl⟩ := e.surjective i
        exact hp j
      exact (Equiv.sum_comp e.toEquiv z).trans (h ha))
  refine ⟨fun i => x (e.symm i), fun i hi => ?_⟩
  have h' : p (e (e.symm i)) := (e.apply_symm_apply i).symm ▸ hi
  have hx' : x (e.symm i + 1) - x (e.symm i) = z (e (e.symm i)) := hx ⟨e.symm i, h'⟩
  change x (e.symm (i + 1)) - x (e.symm i) = z i
  rw [map_add, map_one]
  rw [e.apply_symm_apply] at hx'
  exact hx'

end SHIGURE.LawSupport.Cycle
