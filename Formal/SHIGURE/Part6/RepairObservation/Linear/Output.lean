import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation

/-! # Decision and numerical output of a correction

Section 21.3. A true answer asserts feasibility. A successful numerical
answer gives a fully evaluated correction in the specified module.

## Implementation notes

Booleans are the two actual responses. We specify correctness by an
equivalence to the proposition of solvability, without assuming an
algorithm for deciding it. The exceptional numerical reply is a distinct
constructor of the usual option type, including when H is the zero module.
-/

namespace SHIGURE.Correction

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- Predicate on the decision reply for an input. -/
def Decision (v : V) (z : Bool) : Prop := z = true ↔ E.Solvable v

/-- A positive reply is valid exactly for soluble inputs. -/
theorem decide_true (v : V) : E.Decision v true ↔ E.Solvable v := by
  simp [Decision]

/-- A negative reply is valid exactly for insoluble inputs. -/
theorem decide_false (v : V) : E.Decision v false ↔ ¬ E.Solvable v := by
  simp [Decision]

/-- Equation (21.4). Output either all components or the failure symbol. -/
def Valid (v : V) : Option H → Prop
  | none => ¬ E.Solvable v
  | some h => E.D h = E.rhs v

/-- A vector is accepted precisely by the original equation. -/
theorem valid_some (v : V) (h : H) :
    E.Valid v (some h) ↔ E.D h = E.rhs v := Iff.rfl

/-- Failure may be reported only in the absence of any correction. -/
theorem valid_none (v : V) : E.Valid v none ↔ ¬ E.Solvable v := Iff.rfl

/-- Failure is the complement of the correction image test. -/
theorem valid_none_iff_notMem (v : V) :
    E.Valid v none ↔ E.rhs v ∉ E.D.range := (E.solvable_iff_mem v).not

/-- At least one numerical reply is always valid. -/
theorem exists_valid (v : V) : ∃ z, E.Valid v z := by
  by_cases h : E.Solvable v
  · obtain ⟨x, hx⟩ := h
    exact ⟨some x, hx⟩
  · exact ⟨none, h⟩

/-- The tag of a valid numerical reply already gives a correct decision. -/
theorem decision_of_valid {v : V} {z : Option H} (hz : E.Valid v z) :
    E.Decision v z.isSome := by
  cases z with
  | none => exact (E.decide_false v).mpr hz
  | some x => exact (E.decide_true v).mpr ⟨x, hz⟩

/-- A common numerical answer on a fiber containing a soluble point
must have been a concrete vector, so the right hand sides agree. -/
theorem rhs_eq_of_valid {v w : V} {z : Option H} (hv : E.Solvable v)
    (x : E.Valid v z) (y : E.Valid w z) : E.rhs v = E.rhs w := by
  cases z with
  | none => exact (x hv).elim
  | some h => exact ((E.valid_some v h).mp x).symm.trans y

/-- A correction, including the failure symbol, is shared by every
input with the same right hand side. -/
theorem valid_congr {v w : V} (h : E.rhs v = E.rhs w) (z : Option H) :
    E.Valid v z ↔ E.Valid w z := by
  cases z with
  | none => rw [valid_none_iff_notMem, valid_none_iff_notMem, h]
  | some x => rw [valid_some, valid_some, h]

end SHIGURE.Correction
