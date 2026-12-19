import Formal.SHIGURE.Part5.Diagnostics.LocalVertical
import Formal.SHIGURE.Part5.Diagnostics.BlockCircuit

/-!
# 定理16.6　三角形の非零類

## Implementation notes

例16.7 の面なし三角形では二鎖は零である。一周が垂直部分と退化部分でともに非零類を与えることを直接確認する。
-/

open CategoryTheory CategoryTheory.Limits
open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の一周を垂直部分のサイクルとする。 -/
def circuit : LinearMap.ker (A collapse) :=
  ⟨single (side 0) 1 + single (side 1) 1 + single (side 2) 1, circuit_mem⟩

/-- 例16.7 の一周は最初の辺で 1 を持つ。 -/
theorem circuit_one : circuit.val (side 0) = 1 := by
  classical
  have h₁ : side 1 ≠ side 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg Subtype.val h)
  have h₂ : side 2 ≠ side 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Subtype.val h)
  simp [circuit, h₁, h₂]

/-- 例16.7 の一周と零は異なる垂直ホモロジー類を与える。 -/
theorem vClass_ne : vClass collapse compatible circuit ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := (cls_zero _ _ _ _).mp h
  have e : x = 0 := Finsupp.ext fun f => f.val.elim
  rw [e, map_zero] at hx
  have g := circuit_one
  rw [← hx] at g
  exact zero_ne_one g

/-- 例16.7 の一周は退化部分に含めても零類にならない。 -/
theorem lClass_ne : lClass collapse compatible (cycleL collapse circuit) ≠ 0 := by
  intro h
  obtain ⟨⟨x,y⟩,hx⟩ := (cls_zero _ _ _ _).mp h
  have e : y = 0 := Finsupp.ext fun f => f.val.elim
  apply vClass_ne
  apply (cls_zero _ _ _ _).mpr
  refine ⟨x,?_⟩
  have g := congrArg Prod.fst hx
  rw [l₂_fst, cycleL_apply] at g
  simpa only [e, map_zero, add_zero] using g

/-- 例16.7 は混在面を持たず、κ₀ は全ての入力を零に送る。 -/
theorem κ₀_zero (x : LinearMap.ker (B collapse)) : κ₀ collapse compatible x = 0 := by
  have e : x = 0 := Subtype.ext (Finsupp.ext fun f => f.val.elim)
  rw [e, map_zero]

end Point

end SHIGURE.Diagnostic.Image
