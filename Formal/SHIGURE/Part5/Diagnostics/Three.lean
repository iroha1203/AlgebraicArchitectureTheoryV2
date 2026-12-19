import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# 定義16.1　三項の複体の零延長

## Implementation notes

Mathlib の ShortComplex を整数次数のコチェイン複体として使う。次数 0、1、2 は元の三項で、他の次数では零対象を取る。
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section
namespace SHIGURE.Diagnostic.Three

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  (A : ShortComplex C)

/-- 定義16.1 の次数ごとの対象。 -/
def term : ℤ → C
  | 0 => A.X₁
  | 1 => A.X₂
  | 2 => A.X₃
  | _ => 0

/-- 定義16.1 の隣接微分。 -/
def step : ∀ i : ℤ, term A i ⟶ term A (i + 1)
  | 0 => A.f
  | 1 => A.g
  | _ => 0

/-- 定義16.1 の二乗零は三項の関係式に帰着する。 -/
theorem step_step : ∀ i : ℤ, step A i ≫ step A (i+1) = 0
  | 0 => A.zero
  | 1 => CategoryTheory.Limits.comp_zero
  | .ofNat (_n+2) => CategoryTheory.Limits.zero_comp
  | .negSucc _n => CategoryTheory.Limits.zero_comp

/-- 定義16.1 の三項からなる整数次数の複体。 -/
def complex : CochainComplex C ℤ := CochainComplex.of (term A) (step A) (step_step A)

/-- 定義16.1 の非零となり得る第一の微分。 -/
theorem d_zero : (complex A).d 0 1 = A.f := CochainComplex.of_d _ _ _ 0

/-- 定義16.1 の非零となり得る第二の微分。 -/
theorem d_one : (complex A).d 1 2 = A.g := CochainComplex.of_d _ _ _ 1

end SHIGURE.Diagnostic.Three
