import Formal.SHIGURE.Part6.ObservationSufficiency.CoefficientValidity
import Mathlib.Data.ZMod.Basic

/-! # Valid parameters under reduction of the coefficients

Section 20.3. A genuine equation tests both the input and its proposed
correction. Its unit test also works when the target is the zero ring.

## Implementation notes

Use the same Chapter 8 chart and the same transport as for general tests.
We check the converse by reducing the equations from ℤ to ℤ/2ℤ.
-/

noncomputable section
namespace SHIGURE.Query.CoefficientTests.Correction

open ConstrainedChanges MvPolynomial

universe u v

/-- One equation on the corrected entry, with the constant unit. -/
@[simps]
def chart (R : Type u) [CommRing R] : PolynomialEvaluationChart R where
  coordinateCount := 1
  equationCount := 1
  unitCount := 1
  equation _ := X 0
  unitValue _ := 1

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- No further unknown entries are needed. -/
def entries (x c : R) (_ : Unit) : Fin 1 → R := fun _ => x + c

/-- This chart tests that the correction cancels the input. -/
theorem passes_iff (x c : R) :
    Valid (chart R) entries x c ↔ x + c = 0 := by
  rw [valid_iff]
  simp [PolynomialEvaluationChart.PointCondition, chart, entries]

/-- A valid parameter for every input, also for rings with one element. -/
theorem correct (x : R) : Valid (chart R) entries x (-x) :=
  (passes_iff x _).mpr (add_neg_cancel x)

/-- The transport of the displayed solution works along every coefficient map. -/
theorem carry (f : R →+* S) (x : R) :
    Valid (change f (chart R)) entries (f x) (f (-x)) :=
  valid_map f (chart R) entries entries id
    (fun _ => funext fun _ => (map_add f x (-x)).symm) (correct x)

/-- Reduction can create a solution for a fixed parameter. -/
theorem does_not_reflect :
    ¬ Valid (chart ℤ) entries 0 2 ∧
    Valid (change (Int.castRingHom (ZMod 2)) (chart ℤ)) entries
      ((Int.castRingHom (ZMod 2)) 0) ((Int.castRingHom (ZMod 2)) 2) := by
  constructor
  · rw [passes_iff]
    decide
  · rw [valid_iff]
    refine ⟨(), ?_⟩
    simp only [PolynomialEvaluationChart.PointCondition, change, chart, entries,
      MvPolynomial.map_X, MvPolynomial.aeval_X, map_one, isUnit_one, implies_true,
      and_true, map_zero, zero_add]
    exact fun _ => (by decide : (Int.castRingHom (ZMod 2)) 2 = 0)

end SHIGURE.Query.CoefficientTests.Correction
