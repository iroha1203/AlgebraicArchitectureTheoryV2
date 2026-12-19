import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.DeformComp

/-!
# 定理16.22　強変形収縮の合成と支持包含

## Implementation notes

中間の鎖を `Finsupp.sum_single` で展開し、支持包含に反する出力セルの係数が各項で
零になることを示す。係数の相殺や零因子を許すため、合成の非零係数を中間セルの
存在と同値とはせず、本文の制限に必要な向きだけを用いる。
-/

open Finsupp
universe u v w
namespace SHIGURE.Diagnostic.Deformation

variable {Λ : Type w} [CommRing Λ] {T : Type v}
variable {X Y Z : Type*} {B : X → Set T} {C : Y → Set T} {D : Z → Set T}

/-- 定理16.22 の基底像の支持条件 `Keeps` の合成則。本文の可換係数環上で
二つの写像に課した支持包含を、中間セルごとに推移させる。 -/
theorem Keeps.comp {b : (Y →₀ Λ) →ₗ[Λ] (Z →₀ Λ)} {a : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)}
    (hb : Keeps C D b) (ha : Keeps B C a) : Keeps B D (b.comp a) := by
  intro x z hz
  by_contra h
  apply hz
  rw [LinearMap.comp_apply, ← sum_single (a (single x 1)), map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hzero : b (single y 1) z = 0 := by
    by_contra hne
    exact h ((ha x y (mem_support_iff.mp hy)).trans (hb y z hne))
  change b (single y (a (single x 1) y)) z = 0
  rw [← smul_single_one y, map_smul, Finsupp.smul_apply, hzero, smul_zero]

/-- 定理16.22 の合成ホモトピーに使う `Keeps` の加法則。本文の支持条件を
両項が満たすとき、和の非零係数に寄与する項から包含を得る。 -/
theorem Keeps.add {a b : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)}
    (ha : Keeps B C a) (hb : Keeps B C b) : Keeps B C (a + b) := by
  intro x y hy
  by_cases h : a (single x 1) y = 0
  · rw [LinearMap.add_apply, Finsupp.add_apply, h, zero_add] at hy
    exact hb x y hy
  · exact ha x y h

variable {K L M : Cells.{u}} {U : Support K T} {W : Support L T} {Q : Support M T}

/-- 定理16.22 の `Chain.comp` の支持条件。定義16.1 の三次数について、
本文の二つの鎖写像が保つ支持包含を合成する。 -/
theorem Chain.Supported.comp {b : Chain L M Λ} {a : Chain K L Λ}
    (hb : b.Supported W Q) (ha : a.Supported U W) : (b.comp a).Supported U Q where
  v := hb.v.comp ha.v
  e := hb.e.comp ha.e
  f := hb.f.comp ha.f

/-- 定理16.22 の有限列の帰納段階。本文の支持条件を満たす二つの強変形収縮から、
式(16.22a) の合成の両鎖写像と `h₂ + s₂ h₁ r₂` の支持条件を導く。 -/
theorem Strong.Supported.trans {a : Strong K L Λ} {b : Strong L M Λ}
    (ha : a.Supported U W) (hb : b.Supported W Q) : (a.trans b).Supported U Q where
  r := ha.r.comp hb.r
  s := hb.s.comp ha.s
  h₀ := hb.h₀.add (hb.s.e.comp (ha.h₀.comp hb.r.v))
  h₁ := hb.h₁.add (hb.s.f.comp (ha.h₁.comp hb.r.e))

end SHIGURE.Diagnostic.Deformation
