import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Decoders

/-! # Schedule tests from elimination

## Implementation notes

Proposition 21.9 and Theorem 21.25. A failed anchor search already
gives a common reply. Otherwise the kernel scan is needed for each
schedule. Success means the absence of a counterexample vector.
The validity predicate and the unknown input are used in the proof
only. Both stages are instantiated with the explicit matrix routines.
-/

namespace SHIGURE.Correction.Effective

open Query Query.Decision Query.Enumeration

variable {J : Type*} [DecidableEq J] {X B V Z : Type*} {A : J → Type*}

/-- Always return the given answer. Used on empty and all-insoluble fibers. -/
def constant (A : J → Type*) (z : Z) : Decoder A Z := fun _ => some (fun _ => some z)

/-- A common answer works for every possible schedule. -/
theorem decodes_constant (q : ∀ j, X → A j) (valid : X → Z → Prop) (z : Z)
    (hz : ∀ x, valid x z) : Decodes q valid (constant A z) where
  none_iff js := by
    have hs : Selects (observe q (js.toFinset : Set J)) valid := ⟨fun _ => z, hz⟩
    simp [constant, hs]
  sound _ _ h x := by
    cases h
    exact ⟨z, rfl, hz x⟩

/-- Test a schedule, then decode using only its history. -/
def fromScan (base : Option B) (z : Z) (scan : Finset J → Option V)
    (read : Finset J → History A → Z) : Decoder A Z :=
  match base with
  | none => constant A z
  | some _ => fun js =>
    match scan js.toFinset with
    | none => some (fun h => some (read js.toFinset h))
    | some _ => none

/-- Exact failure condition. A failed anchor alone can never reject a schedule. -/
theorem fromScan_none_iff (base : Option B) (z : Z) (scan : Finset J → Option V)
    (read : Finset J → History A → Z) (js : List J) :
    fromScan base z scan read js = none ↔
      (∃ b, base = some b) ∧ ∃ u, scan js.toFinset = some u := by
  cases base <;> cases hs : scan js.toFinset <;> simp [fromScan, constant, hs]

/-- Bridge the two finite tests to the full procedure-generation theorem.
The reader need only be justified for real histories of passing lists. -/
theorem decodes_fromScan (q : ∀ j, X → A j) (valid : X → Z → Prop)
    (base : Option B) (z : Z) (scan : Finset J → Option V)
    (read : Finset J → History A → Z)
    (empty : base = none → ∀ x, valid x z)
    (test : ∀ b, base = some b → ∀ s, scan s = none ↔
      Selects (observe q (s : Set J)) valid)
    (ok : ∀ js : List J, scan js.toFinset = none → ∀ x,
      valid x (read js.toFinset (record q x js))) :
    Decodes q valid (fromScan base z scan read) := by
  cases hb : base with
  | none => exact decodes_constant q valid z (empty hb)
  | some b =>
    constructor
    · intro js
      rw [fromScan_none_iff, ← test b hb]
      cases scan js.toFinset <;> simp
    · intro js d h x
      cases hs : scan js.toFinset with
      | none =>
        simp only [fromScan, hs, Option.some.injEq] at h
        subst d
        exact ⟨_, rfl, ok js hs x⟩
      | some _ => simp [fromScan, hs] at h

end SHIGURE.Correction.Effective
