import Formal.SHIGURE.Part6.OccurrenceIdentity.RecordExamples
import Formal.SHIGURE.Part6.OccurrenceIdentity.SoundSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.TestEnumeration

/-! # Finite comparison examples for Definition 17.4 and Proposition 17.8

## Implementation notes

Use the three occurrences and enumeration of `RecordExamples`. The reading
recognizes `a`. An optional constant quotient evaluator lets the same finite
search distinguish a class containing two different values from a prescribed
evaluation error on a singleton class. Testing class constancy alone would
miss the second failure.
-/

namespace SHIGURE.Occurrence.ComparisonExamples

open RecordExamples

/-- The reading of Definition 17.4 with an optional prescribed constant. -/
def recognizesA (p : Option Bool) : Reading (carrier ()) where
  Result := Bool
  read x := Part.some (x == a)
  prescribed _ := p.map fun v _ => Part.some v

/-- A singleton vocabulary isolates condition 3 of Definition 17.4. -/
def vocabulary (p : Option Bool) : Vocabulary (σ := sig) carrier where
  subsets _ := ∅
  uses _ := {recognizesA p}

/-- Finite input for the test enumeration of Proposition 17.8. -/
def lists (p : Option Bool) : (vocabulary p).Lists where
  subsets := []
  uses _ := [⟨recognizesA p, rfl⟩]
  mem_subsets _ Q := False.elim Q.property
  mem_uses _ f := List.mem_singleton.mpr (Subtype.ext f.property)

/-- Decide each comparison of Proposition 17.8 by comparing Boolean outputs. -/
def decideComparison (p : Option Bool) (k : Candidate (σ := sig) carrier)
    (t : Test (vocabulary p)) : Decidable (Test.Passes k.family t) := by
  cases t with
  | subset _ _ h _ _ => exact False.elim h
  | reading s f hf x y =>
    obtain rfl : f = recognizesA p := hf
    letI := k.decideRel s x y
    exact decidable_of_iff ((k.family s).r x y → (x == a) = (y == a))
      ⟨fun h r => congrArg Part.some (h r), fun h r => Part.some_injective (h r)⟩
  | syntaxEval s f hf x =>
    obtain rfl : f = recognizesA p := hf
    cases p with
    | none => exact isTrue fun _ h => nomatch h
    | some v =>
      exact decidable_of_iff ((x == a) = v)
        ⟨fun h _ hg => by rw [← Option.some.inj hg]; exact congrArg Part.some h,
          fun h => Part.some_injective (h _ rfl)⟩

/-- The concrete search of Proposition 17.8 uses all generated tests. -/
def inspection (p : Option Bool) : Inspection (vocabulary p) :=
  Inspection.ofList ((enumeration false).tests (lists p))
    ((enumeration false).mem_tests (lists p)) (decideComparison p)

/-- Equality on the three occurrences with its decision procedure. -/
def discrete : Candidate (σ := sig) carrier := ⟨equality, fun _ x y => decEq x y⟩

/-- The partition merging exactly `a` and `b` in the comparison. -/
def mergeAB : Candidate (σ := sig) carrier :=
  ⟨partition, fun _ x y => decEq (x == c) (y == c)⟩

/-- Proposition 17.8. The search reports the differing pair or the incorrect
prescribed value, and accepts equality with the unrestricted evaluator. -/
theorem inspection_results :
    (inspection none).check discrete = none ∧
    (inspection none).check mergeAB = some (.reading () (recognizesA none) rfl a b) ∧
    (inspection (some false)).check discrete =
      some (.syntaxEval () (recognizesA (some false)) rfl a) :=
  ⟨rfl, rfl, rfl⟩

/-- In Definition 17.4 the same reading descends for equality and fails for
the merged pair. The witness is the actual comparison on `a` and `b`. -/
theorem reading_comparison :
    let t : Test (vocabulary none) := .reading () (recognizesA none) rfl a b
    Test.Passes equality t ∧ ¬ Test.Passes partition t ∧
    (recognizesA none).Descends (equality ()) ∧
    ¬ (recognizesA none).Descends (partition ()) := by
  have h := (inspection none).correct mergeAB _ inspection_results.2.1
  exact ⟨(inspection none).complete discrete inspection_results.1 _, h,
    ((recognizesA none).descends_iff rfl).mpr (fun _ _ e => congrArg _ e),
    fun d => h (((Test.reading_iff _ _).mp d).1 a b)⟩

/-- Definition 17.4 requires the prescribed evaluation to agree even when
the quotient identifies no distinct occurrences. -/
theorem incorrect_prescription :
    ¬ Test.Passes equality (.syntaxEval (V := vocabulary (some false)) ()
      (recognizesA (some false)) rfl a) ∧
    ¬ (recognizesA (some false)).Descends (equality ()) := by
  have h := (inspection (some false)).correct discrete _ inspection_results.2.2
  exact ⟨h, fun d => h (((Test.reading_iff _ _).mp d).2 a)⟩

end SHIGURE.Occurrence.ComparisonExamples
