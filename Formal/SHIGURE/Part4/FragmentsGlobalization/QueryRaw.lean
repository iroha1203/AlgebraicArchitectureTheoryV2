import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryDecode

/-! # Reading Section 13.1 entries through the finite queries of Definition 3.8

The sample supplies the actual input tuple. Raw recording keeps the output even
when the sample has no name for it. Two-sided recording distinguishes positive
and negative answers to relation and domain queries.
-/

namespace SHIGURE.Queries

open ValueFragment

universe u v

variable {sig : Signature.{u}} {Name : sig.SortType → Type v}
  (A : Structure sig) (sample : Samples Name A.carrier) [Finite (Σ s, Name s)]

/-- On a finite sample, a raw total query returns the Section 13.1 table entry. -/
theorem read_raw_total (f : sig.Total) (xs : Assignment Name (sig.totalArity f).inputs) :
    (Query.value (.total f) xs .raw).read A sample =
      some ⟨read A (.total f (sample.tuple xs))⟩ :=
  Query.read_value_raw (A := A) sample (.total f) xs ((A.graph_total_iff f _ _).2 rfl)

/-- The same comparison with the Section 13.1 table holds for a named quantity input. -/
theorem read_raw_quantity (q : sig.Quantity) (xs : Assignment Name (sig.quantityArity q).inputs) :
    (Query.value (.quantity q) xs .raw).read A sample =
      some ⟨read A (.quantity q (sample.tuple xs))⟩ :=
  Query.read_value_raw (A := A) sample (.quantity q) xs ((A.graph_quantity_iff q _ _).2 rfl)

/-- A raw query in Definition 3.8 gives a specified output exactly when the
Section 13.1 entry is defined and has that output. -/
theorem read_raw_partial_eq_some_iff (p : sig.Partial)
    (xs : Assignment Name (sig.partialArity p).inputs) (y : A.carrier (sig.partialArity p).output) :
    (Query.value (.partialOp p) xs .raw).read A sample = some ⟨y⟩ ↔
      ∃ h : (read A (.partialOp p (sample.tuple xs))).Dom,
        (read A (.partialOp p (sample.tuple xs))).get h = y := by
  constructor
  · intro hy
    by_cases h : (read A (.partialOp p (sample.tuple xs))).Dom
    · have hv := Query.read_value_raw (A := A) sample (.partialOp p) xs
        (value := (read A (.partialOp p (sample.tuple xs))).get h) ⟨h, rfl⟩
      exact ⟨h, congrArg ULift.down (Option.some.inj (hv.symm.trans hy))⟩
    · have hn := Query.read_value_undefined (A := A) sample (.partialOp p) xs .raw h
      cases hn.symm.trans hy
  · intro hy
    exact Query.read_value_raw (A := A) sample (.partialOp p) xs (value := y) hy

/-- A recorded empty answer in Definition 3.8 detects precisely the negative
domain answer in Section 13.1 for this named tuple. -/
theorem read_raw_partial_eq_none_iff (p : sig.Partial)
    (xs : Assignment Name (sig.partialArity p).inputs) :
    (Query.value (.partialOp p) xs .raw).read A sample = none ↔
      ¬ (read A (.partialOp p (sample.tuple xs))).Dom := by
  constructor
  · intro hn h
    have hv := (read_raw_partial_eq_some_iff A sample p xs
      ((read A (.partialOp p (sample.tuple xs))).get h)).2 ⟨h, rfl⟩
    cases hn.symm.trans hv
  · exact Query.read_value_undefined (A := A) sample (.partialOp p) xs .raw

/-- The explicit two-sided domain query in Definition 3.8 recovers the domain
component of the Section 13.1 partial entry. -/
theorem read_both_domain_true_iff (p : sig.Partial)
    (xs : Assignment Name (sig.partialArity p).inputs) :
    ((Query.truth .both (.domain p xs)).read A sample).down = true ↔
      (read A (.partialOp p (sample.tuple xs))).Dom := by
  rw [Query.read_truth]
  exact TruthRecording.record_both_eq_true _

/-- The positive relation answer on a finite sample detects the Section 13.1 fact. -/
theorem read_both_relation_true_iff (r : sig.Rel) (xs : Assignment Name (sig.relInputs r)) :
    ((Query.truth .both (.relation r xs)).read A sample).down = true ↔
      (read A (.relation r (sample.tuple xs))).down := by
  rw [Query.read_truth]
  exact TruthRecording.record_both_eq_true _

/-- The negative relation answer on a finite sample detects failure of the Section 13.1 fact. -/
theorem read_both_relation_false_iff (r : sig.Rel) (xs : Assignment Name (sig.relInputs r)) :
    ((Query.truth .both (.relation r xs)).read A sample).down = false ↔
      ¬ (read A (.relation r (sample.tuple xs))).down := by
  rw [Query.read_truth]
  exact TruthRecording.record_both_eq_false _

end SHIGURE.Queries
