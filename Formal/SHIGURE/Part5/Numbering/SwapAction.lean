import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# 例D.10　二根の交換作用

## Implementation notes

番号を二つ選んで根上の関数を Bool 上の関数で表す。
二根の交換は関数の前合成であり、作用が自明となる係数でも同じ式を使う。
固定部分と反対称部分には線形写像の等化部分加群を使う。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

variable (Λ : Type*) [Ring Λ]

/-- 例D.10 で二根を交換したときの関数の引き戻し。 -/
def exchange : Module.End Λ (Bool → Λ) where
  toFun x i := x (!i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例D.10 の交換を点ごとに計算する。 -/
theorem exchange_apply (x : Bool → Λ) (i : Bool) : exchange Λ x i = x (!i) := rfl

/-- 例D.10 の二根の交換は二乗が恒等。 -/
theorem exchange_involutive : Function.Involutive (exchange Λ) := by
  intro x
  funext i
  simp [exchange_apply]

variable {Λ} {M : Type*} [AddCommGroup M] [Module Λ M]

/-- 例D.10 の交換を一般の自己準同型に置き換えた固定部分。 -/
abbrev fixed (τ : Module.End Λ M) := LinearMap.eqLocus τ LinearMap.id

/-- 例D.10 の反対称部分。係数の標数を制限せず定義する。 -/
abbrev anti (τ : Module.End Λ M) := LinearMap.eqLocus τ (-LinearMap.id)

/-- 例D.10 の固定部分への所属。 -/
theorem mem_fixed (τ : Module.End Λ M) (x : M) : x ∈ fixed τ ↔ τ x = x := Iff.rfl

/-- 例D.10 の反対称部分への所属。 -/
theorem mem_anti (τ : Module.End Λ M) (x : M) : x ∈ anti τ ↔ τ x = -x := Iff.rfl

/-- 例D.10 の二根に対する固定部分は対角。 -/
theorem fixed_iff (x : Bool → Λ) : x ∈ fixed (exchange Λ) ↔ x false = x true := by
  rw [mem_fixed]
  constructor
  · exact fun h => congrFun h true
  · intro h
    funext i
    cases i
    · exact h.symm
    · exact h

end SHIGURE.Diagnostic.Swap
