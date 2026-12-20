import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Basis

/-!
# 20.6 節　一次の核の中で零次微分の像を生成する行列

## Implementation notes

零次の標準基底の微分を取り、面の行列から計算した自由座標に書き直す。
定義16.1 の微分の合成が零であるため、この座標への移動は零次微分の像上で可逆である。
-/

namespace SHIGURE.LawSupport.FaceTest.Numbers

open Diagnostic Smith Matrix
universe u r

variable {K : Cells.{u}} (b : Numbers K) (k : Type r) [Field k] [DecidableEq k]

/-- 20.6 節の一次の閉元空間における零次微分の像の生成行列。 -/
def relations : Mat k (b.cycles k) b.vertices :=
  matrix b.v (Equiv.refl _) ((b.cycleCoords k).comp (d₀ k K))

/-- 生成行列の作用は頂点関数を微分してから閉元の係数を読むことに等しい。 -/
theorem relations_mulVec (a : Fin b.vertices → k) :
    b.relations k *ᵥ a = b.cycleCoords k (d₀ k K ((coords k b.v).symm a)) := by
  rw [relations, matrix_mulVec]
  rfl

/-- 閉元が完全元になることは、閉元の係数が生成行列の像に属することと同値。 -/
theorem relations_iff (x : K.E → k) (hx : d₁ k K x = 0) :
    (∃ a, b.relations k *ᵥ a = b.cycleCoords k x) ↔ ∃ z, d₀ k K z = x := by
  constructor
  · rintro ⟨a, ha⟩
    rw [relations_mulVec] at ha
    let z := (coords k b.v).symm a
    have hz : d₁ k K (d₀ k K z) = 0 := by
      rw [d₁_eq, d₀_eq, ← LinearMap.comp_apply, Cells.d1_comp_d0, LinearMap.zero_apply]
    refine ⟨z, ?_⟩
    exact (b.cycle_cycleCoords k _ hz).symm.trans
      ((congrArg (b.cycle k) ha).trans (b.cycle_cycleCoords k _ hx))
  · rintro ⟨z, rfl⟩
    exact ⟨coords k b.v z, by rw [relations_mulVec, LinearEquiv.symm_apply_apply]⟩

end SHIGURE.LawSupport.FaceTest.Numbers
