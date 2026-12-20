import Formal.SHIGURE.Part6.RepairObservation.Linear.Questions
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Modular

/-! # Products of additive questions in Setting 21.22

## Implementation notes

The product of a selected family of additive homomorphisms records the
same tuple as the history model. This permits arbitrary abelian groups
as answers and specializes to exact and residue questions without
adding any auxiliary variables to the observation or to its kernel.
-/

namespace SHIGURE.Correction

open Query.Decision
variable {n : ℕ} {J : Type*}

namespace Integral

variable {A : J → Type*} [∀ j, AddCommGroup (A j)] (Q : ∀ j, (Fin n → ℤ) →+ A j)

/-- Setting 21.22. Collect the answers at exactly the selected indices. -/
def readings (s : Set J) : (Fin n → ℤ) →+ (∀ j : s, A j.val) :=
  (measurement (fun j => (Q j).toIntLinearMap) s).toAddMonoidHom

/-- Projection recovers the named observation even for infinite selections. -/
theorem readings_apply (s : Set J) (v : Fin n → ℤ) (j : s) :
    readings Q s v j = Q j.val v := rfl

/-- The product kernel consists of directions invisible to each reading. -/
theorem mem_readings_ker (s : Set J) (t : Fin n → ℤ) :
    t ∈ (readings Q s).ker ↔ ∀ j ∈ s, Q j t = 0 :=
  measurement_zero (fun j => (Q j).toIntLinearMap) s t

/-- The product on the translate is the tuple of replies in the
deterministic observation model of Theorem 21.23. -/
theorem readings_eq_observe (F : Set (Fin n → ℤ)) (s : Set J) (v : F) :
    readings Q s v.val = observe (fun j (x : F) => Q j x.val) s v := rfl

end Integral

namespace Effective.Rows

open Matrix
variable (O : Rows ℤ J n)

/-- Reading the exact and modular question family in (21.15) gives
the same homomorphism as the finite solver's selected observation. -/
theorem observe_eq_readings (s : Finset J) :
    O.observe s = Integral.readings O.ask (s : Set J) := by
  ext v j
  rfl

/-- For exact readings there is no difference between equality of
answers and equality of the original integer row values. -/
theorem exact_iff (j : J) (h : O.m j = 0) (v w : Fin n → ℤ) :
    O.ask j v = O.ask j w ↔ (O.A *ᵥ v) j = (O.A *ᵥ w) j := by
  rw [O.ask_apply j w, O.ask_cast_iff, h, zero_dvd_iff, sub_eq_zero]

/-- Positive moduli read precisely the specified congruence classes. -/
theorem residue_iff (j : J) {m : ℕ} (h : O.m j = (m : ℤ)) (v w : Fin n → ℤ) :
    O.ask j v = O.ask j w ↔ (O.A *ᵥ v) j ≡ (O.A *ᵥ w) j [ZMOD m] := by
  rw [O.ask_apply j w, O.ask_cast_iff, h, Int.modEq_iff_dvd, dvd_sub_comm]

end Effective.Rows
end SHIGURE.Correction
