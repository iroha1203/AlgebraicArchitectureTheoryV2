import Formal.SHIGURE.Part4.Ariadne.FiberInputData

/-! # Both signs of solvability and distinct translations in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

namespace Test

/-- Integer coefficients in every degree, with all differentials zero. -/
def complex : CochainComplex Ab.{0} ℕ :=
  CochainComplex.of (fun _ => AddCommGrpCat.of ℤ) (fun _ => 0)
    (fun _ => Limits.zero_comp)

/-- Every adjacent differential on the test complex is zero. -/
theorem diff (n : ℕ) : complex.d n (n+1) = 0 :=
  CochainComplex.of_d _ _ _ n

/-- Every integer gives a closed defect. -/
theorem closed (z : ℤ) : complex.d 2 3 z = 0 := by
  rw [diff 2]
  rfl

/-- The neutral defect admits the zero correction. -/
def origin : Object complex (0 : ℤ) where
  value := (0 : ℤ)
  law := by rw [diff 1]; exact (neg_zero : -(0 : ℤ) = 0).symm

/-- The closed defect one admits no correction in the same complex. -/
theorem impossible : IsEmpty (Object complex (1 : ℤ)) := by
  refine ⟨fun a => ?_⟩
  have h := a.law
  rw [diff 1] at h
  exact (by decide : (0 : ℤ) ≠ -1) h

/-- Every integer still gives a reidentification of the same object. -/
def loop (z : ℤ) : origin ⟶ origin :=
  ⟨z, by rw [diff 0]; exact (add_zero (0 : ℤ)).symm⟩

/-- Distinct translations survive even though they have the same differential. -/
theorem distinct : loop 1 ≠ 𝟙 origin :=
  fun h => (by decide : (1 : ℤ) ≠ 0) (congrArg Move.label h)

end Test

end SHIGURE.Ariadne.Recovery
