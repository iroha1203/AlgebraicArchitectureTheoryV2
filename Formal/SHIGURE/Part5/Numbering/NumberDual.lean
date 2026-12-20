import Formal.SHIGURE.Part5.Numbering.NumberQuadratic
import Mathlib.Algebra.DualNumber

/-!
# 命題D.9・定理16.32　双対数環の一根と大域切断の不存在

## Implementation notes

体への写像で消える冪零元が、その元の平方根を持つとは限らない。定数項が零の元を二乗して
直接計算し、同じ計算から素スペクトルの一元性も導く。幾何の標数は制限しない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
open TrivSqZeroExt
variable (k : Type u) [Field k]

/-- 命題D.9 末尾の双対数。定数項が零ならその二乗は零である。 -/
theorem dual_sq_zero (a : DualNumber k) (h : a.fst = 0) : a ^ 2 = 0 := by
  rw [pow_two]
  ext <;> simp [h]

/-- 命題D.9 の反例ではすべての素イデアルが定数項の核である。 -/
theorem dual_mem (p : PrimeSpectrum (DualNumber k)) (a : DualNumber k) :
    a ∈ p.asIdeal ↔ a.fst = 0 := by
  constructor
  · intro h
    by_contra hn
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
  · intro h
    exact p.isPrime.mem_of_pow_mem 2 (by rw [dual_sq_zero k a h]; exact Ideal.zero_mem _)

/-- 命題D.9 末尾の反例の基底は一点である。 -/
theorem dual_subsingleton : Subsingleton (PrimeSpectrum (DualNumber k)) := by
  constructor
  intro p q
  apply PrimeSpectrum.ext
  ext a
  rw [dual_mem, dual_mem]

/-- 命題D.9 末尾の反例で、平方根があれば定数項が零となるため矛盾する。 -/
theorem sq_ne_eps (a : DualNumber k) : a ^ 2 ≠ DualNumber.eps := by
  intro e
  have h := congrArg TrivSqZeroExt.fst e
  rw [pow_two, fst_mul, DualNumber.fst_eps] at h
  have he := congrArg TrivSqZeroExt.snd ((dual_sq_zero k a (mul_self_eq_zero.mp h)).symm.trans e)
  exact zero_ne_one (α := k) he

/-- 命題D.9 末尾の反例の根スキームに大域切断は存在しない。 -/
theorem dual_no_section :
    IsEmpty (Section (projection (radical (DualNumber.eps : DualNumber k)))) :=
  ⟨fun s => sq_ne_eps k _ (radicalSections _ s).property⟩

/-- 命題D.9 末尾の同じ例で、任意の体への係数写像で相異なる根は零だけ。 -/
theorem dual_values {Ω : Type u} [Field Ω] (b : DualNumber k →+* Ω) :
    values (radical DualNumber.eps) b = {0} := by
  have hb : b DualNumber.eps = 0 := by
    apply mul_self_eq_zero.mp
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  ext a
  rw [mem_values, eval_map, radical_eval₂, hb]
  simp

end SHIGURE.Diagnostic.Numbering
