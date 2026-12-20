import Formal.SHIGURE.Part6.RepairObservation.Plans.Known

/-! # Observable branches of the field decoders

## Implementation notes

Proposition 21.9. The first elimination either excludes all inputs or
returns an affine family. On that family the anchor search either gives
an immediate common answer or requires a successful scan. Expose the
returned decoder and the scan result together so a negative answer can
subsequently be certified from its history.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration
universe r j

variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [LinearOrder J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)

/-- Empty input admits both constant procedures regardless of the rows. -/
theorem field_empty (e : known D B b L s = none) :
    fieldDecision D B b L s A = constant _ false ∧
    fieldNumerical D B b L s A = constant _ none := by
  rw [fieldDecision, fieldNumerical, e]
  exact ⟨rfl, rfl⟩

/-- When a family has been found, both searches use that same family
and the original observation rows, including on unreduced schedules. -/
theorem field_of_known {P} (e : known D B b L s = some P) :
    fieldDecision D B b L s A =
      P.decisionDecoder (fieldStrategy K) (linearRows A) (fun _ => id) ∧
    fieldNumerical D B b L s A =
      P.numericalDecoder (fieldStrategy K) (linearRows A) (fun _ => id) := by
  rw [fieldDecision, fieldNumerical, e]
  exact ⟨rfl, rfl⟩

/-- A nonempty but insoluble family uses no observation in either problem. -/
theorem field_insoluble {P} (e : known D B b L s = some P)
    (ha : P.anchor (fieldStrategy K) = none) :
    fieldDecision D B b L s A = constant _ false ∧
    fieldNumerical D B b L s A = constant _ none := by
  obtain ⟨d, f⟩ := field_of_known D B b L s A e
  rw [d, f, Data.decisionDecoder, Data.numericalDecoder, ha]
  exact ⟨rfl, rfl⟩

/-- With an anchor, an accepted schedule passes the kernel scan and
its decoder reads exactly the indicated function of the history. -/
theorem fromScan_selected {C V Z : Type*} {Y : J → Type*} {base : Option C} {c : C}
    {z : Z} {scan : Finset J → Option V} {read : Finset J → History Y → Z}
    {js : List J} {d : History Y → Option Z} (e : base = some c)
    (hd : fromScan base z scan read js = some d) :
    scan js.toFinset = none ∧ d = fun h => some (read js.toFinset h) := by
  cases hs : scan js.toFinset with
  | some _ => simp [fromScan, e, hs] at hd
  | none =>
    simp only [fromScan, e, hs, Option.some.injEq] at hd
    exact ⟨rfl, hd.symm⟩

end SHIGURE.Correction.Effective
