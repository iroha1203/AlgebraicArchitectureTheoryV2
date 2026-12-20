import Formal.SHIGURE.Part6.RepairObservation.Plans.Exact

/-! # The solver on the original known-information equations

## Implementation notes

Proposition 21.9. Supply only the five input matrices and vectors
and the table of allowed rows. We keep an empty fiber distinct from
a nonempty fiber with no solution. In the former case every schedule
passes vacuously and the empty one is cheapest.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [LinearOrder J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)

/-- The equation before processing the known-information rows. -/
abbrev problem : Correction K (Fin n → K) (Fin p → K) (Fin q → K) :=
  ⟨D.mulVecLin, B.mulVecLin, b⟩

/-- The original known-information fiber. -/
abbrev inputs : Set (Fin n → K) := {v | L *ᵥ v = s}

/-- Decision algorithm, including the preliminary consistency test. -/
def fieldDecision : Decoder (fun _ : J => K) Bool :=
  match known D B b L s with
  | none => constant _ false
  | some P => P.decisionDecoder (fieldStrategy K) (linearRows A) (fun _ => id)

/-- Numerical algorithm, keeping absence of a decoder separate from an
answer that the correction equation has no solution. -/
def fieldNumerical : Decoder (fun _ : J => K) (Option (Fin p → K)) :=
  match known D B b L s with
  | none => constant _ none
  | some P => P.numericalDecoder (fieldStrategy K) (linearRows A) (fun _ => id)

/-- Proposition 21.9. Failure and success of each decision test on the
original equations, with correctness for every realizable history. -/
theorem fieldDecision_decodes :
    Decodes (ask (inputs L s) (probes A)) (fun v => (problem D B b).Decision v.val)
      (fieldDecision D B b L s A) := by
  unfold fieldDecision
  cases h : known D B b L s with
  | none =>
    apply decodes_constant
    intro x
    exact ((known_none_iff D B b L s).mp h ⟨x.val, x.property⟩).elim
  | some P =>
    have eq : P.F = inputs L s := (known_some _ _ _ _ _ h).2.2.2.2
    have es : P.E = problem D B b := known_equation _ _ _ _ _ h
    rw [← eq, ← es]
    exact P.field_decision A

/-- Proposition 21.9. Exact test and correct numerical output on the
given matrices, including the empty and all-insoluble cases. -/
theorem fieldNumerical_decodes :
    Decodes (ask (inputs L s) (probes A)) (fun v => (problem D B b).Valid v.val)
      (fieldNumerical D B b L s A) := by
  unfold fieldNumerical
  cases h : known D B b L s with
  | none =>
    apply decodes_constant
    intro x
    exact ((known_none_iff D B b L s).mp h ⟨x.val, x.property⟩).elim
  | some P =>
    have eq : P.F = inputs L s := (known_some _ _ _ _ _ h).2.2.2.2
    have es : P.E = problem D B b := known_equation _ _ _ _ _ h
    rw [← eq, ← es]
    exact P.field_numerical A

end SHIGURE.Correction.Effective
