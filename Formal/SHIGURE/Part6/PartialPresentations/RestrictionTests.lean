import Formal.SHIGURE.Part6.PartialPresentations.ComputedRestrictions
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot

/-! # Tests of Theorem 18.18 over the integers and effective fields

## Implementation notes

The four tests check whether the image is a singleton, whether the
queried value occurs, whether it has exactly one lift, and whether the
global equation has exactly one solution. Use `imagePoint_none_iff` to
detect an empty image and `findLift_some` to check a computed lift.
-/

namespace SHIGURE.Observation.Repair

open Smith Matrix
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [DecidableEq R] {m n l : ℕ}
variable (M : Mat R m n) (b : Fin m → R) (L : Mat R l n) (c : Fin l → R)

/-- Test the image, the requested lift, its uniqueness and global uniqueness. -/
def tests (D : Strategy R) : Bool × Bool × Bool × Bool :=
  (@decide _ (decideImageSingleton M b L D), @decide _ (decideRange M b L c D),
    @decide _ (decideLift M b L c D), @decide _ (decideSingletons M b L D))

/-- Read each result independently, without assuming the system is feasible. -/
theorem tests_spec (D : Strategy R) :
    let t := tests M b L c D
    (t.1 = true ↔ ∃ z, Set.range (restriction M b L) = {z}) ∧
    (t.2.1 = true ↔ c ∈ Set.range (restriction M b L)) ∧
    (t.2.2.1 = true ↔ ∃! p, p ∈ lifts M b L c) ∧
    (t.2.2.2 = true ↔ ∃! p, M *ᵥ p = b) := by
  simp only [tests, decide_eq_true_eq, unique_iff_singletons M b L, true_and]

/-- Effective integral tests of (18.6) by Lemma 21.24. -/
def integerTests (A : Mat ℤ m n) (y : Fin m → ℤ) (Q : Mat ℤ l n) (z : Fin l → ℤ) :=
  tests A y Q z integerStrategy

/-- The integral computation is the common test with Euclidean pivots. -/
theorem integerTests_eq (A : Mat ℤ m n) (y : Fin m → ℤ) (Q : Mat ℤ l n) (z : Fin l → ℤ) :
    integerTests A y Q z = tests A y Q z integerStrategy := rfl

/-- Effective field tests of (18.6) by elimination with unit pivots. -/
def fieldTests {K : Type u} [Field K] [DecidableEq K]
    (A : Mat K m n) (y : Fin m → K) (Q : Mat K l n) (z : Fin l → K) :=
  tests A y Q z (fieldStrategy K)

/-- The field computation uses the same specification as the integral one. -/
theorem fieldTests_eq {K : Type u} [Field K] [DecidableEq K]
    (A : Mat K m n) (y : Fin m → K) (Q : Mat K l n) (z : Fin l → K) :
    fieldTests A y Q z = tests A y Q z (fieldStrategy K) := rfl

end SHIGURE.Observation.Repair
