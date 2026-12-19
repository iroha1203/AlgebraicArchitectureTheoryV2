import Formal.SHIGURE.Part5.Arithmetic.PeriodTest
import Formal.SHIGURE.Part5.Arithmetic.TriangleTorsion

/-!
# 例16.30　無面三角形の双対整数ホモロジーの基底

## Implementation notes

命題C.9 の下界は基底を表すサイクルの双対ノルムを使う。自由部分の階数だけでは
代表を特定できないため、例C.8 の微分像の判定を使って全双対サイクルを周回
サイクルの整数倍で表し、その類を唯一の基底ベクトルに選ぶ。
-/

open Module
noncomputable section
namespace SHIGURE.IntegerRegulator.Period
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period Two

/-- 例16.30 の `circuit` の生成性。任意の双対サイクルは例C.8 の
`mem_range_triangle_iff` によって周期零の辺を消し、周期 1 の辺で値が決まる。 -/
theorem cycle_eq_smul_circuit (c : Cycle (complex triangle) 1) :
    c = c.val ![1,0,0] • circuit := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change Fin 3 → ℤ at z
  let t := z 0 + z 1 + z 2
  have hz : z - t • ![1,0,0] ∈ LinearMap.range triangle.mulVecLin := by
    rw [mem_range_triangle_iff]
    simp [t]
    ring
  obtain ⟨x, hx⟩ := hz
  have h : c.val (((complex triangle).d 0 1).hom x) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp c.property) x
  rw [Three.d_zero] at h
  let f : Dual ℤ (Fin 3 → ℤ) := c.val
  change f (triangle.mulVecLin x) = 0 at h
  rw [hx, map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm] at h
  exact h

/-- 例16.30 で命題C.9 に渡す整数基底。生成性は `cycle_eq_smul_circuit` と
商写像の全射性から、独立性は `circuit_test` の周期 1 から従う。 -/
def circuitBasis : Basis (Fin 1) ℤ (FreePart (complex triangle) 1) := by
  refine Basis.mk (v := fun _ => freeClass (complex triangle) 1 circuit) ?_ ?_
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    rw [Fintype.sum_unique] at ha
    rw [Subsingleton.elim i default]
    have h := congrArg (onFree (complex triangle) 1 (edge ![1,0,0])) ha
    rwa [map_smul, circuit_test.1, smul_eq_mul, mul_one, map_zero] at h
  · have hs : Function.Surjective (freeClass (complex triangle) 1) :=
      (Submodule.mkQ_surjective _).comp (chainClass_surjective _ 1)
    intro y _
    obtain ⟨c, rfl⟩ := hs y
    rw [cycle_eq_smul_circuit c, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- 例16.30 の `circuitBasis` の計算式。命題C.9 の基底代表に
三辺を一周する `circuit` を指定する。添字は構成済みの基底から得る。 -/
theorem circuitBasis_apply (i : Fin 1) :
    circuitBasis i = freeClass (complex triangle) 1 circuit :=
  Basis.mk_apply _ _ i

end SHIGURE.IntegerRegulator.Period
