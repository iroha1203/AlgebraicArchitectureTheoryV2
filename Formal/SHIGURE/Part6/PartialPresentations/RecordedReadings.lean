import Formal.SHIGURE.Part6.PartialPresentations.Readings
import Formal.SHIGURE.Part6.PartialPresentations.EntryTest

/-! # Primitive lookups for Construction 18.5

## Implementation notes

Only the record set enters a lookup. Consulting completions would propagate
slot correlations and background constraints into Construction 18.5.
We read a concrete output and a positive graph bit as two presentations
of the same pair. A slot-valued output still records domain membership
(Definition 18.1), and an absent domain excludes every output pair.

Classical choice reads one recorded value on arbitrary carriers, including
the case of no ambient default. Functionality in any one completion makes
that choice unique. Positive records take precedence on conflicting input,
where Definition 18.4 already separates inconsistency from evaluation.
-/

namespace SHIGURE.Observation.Presentation

universe u
variable {σ : Signature.{u}} {F : Frame σ} (P : Presentation F)

/-- The two kinds of concrete positive pair in Definition 18.1. -/
def recordedOutputs (e : Operation σ) (x : Assignment F.carrier e.arity.inputs) :
    Set (F.carrier e.arity.output) :=
  {y | .output e x (.known y) ∈ P.records ∨ .graph e x y (.known ⟨true⟩) ∈ P.records}

/-- Expand a concrete pair into the two alternative records. -/
theorem mem_recordedOutputs_iff (e : Operation σ) (x y) :
    y ∈ P.recordedOutputs e x ↔
      .output e x (.known y) ∈ P.records ∨ .graph e x y (.known ⟨true⟩) ∈ P.records :=
  Iff.rfl

/-- To rule out concrete values, inspect only literal outputs and positive graph bits. -/
theorem not_recordedOutputs_nonempty_iff (e : Operation σ) (x) :
    ¬ (P.recordedOutputs e x).Nonempty ↔ ∀ y,
      .output e x (.known y) ∉ P.records ∧ .graph e x y (.known ⟨true⟩) ∉ P.records := by
  simp only [Set.Nonempty, mem_recordedOutputs_iff, not_exists, not_or]

/-- Only a partial operation can have an explicitly absent domain bit. -/
def absentInputs : (e : Operation σ) → Set (Assignment F.carrier e.arity.inputs)
  | .total _ => ∅
  | .quantity _ => ∅
  | .partialOp p => {x | .domain p x (.known ⟨false⟩) ∈ P.records}

/-- Reduce absence at total operations to the empty set. -/
@[simp] theorem absentInputs_total (f : σ.Total) : P.absentInputs (.total f) = ∅ := rfl

/-- Reduce absence at quantities to the empty set. -/
@[simp] theorem absentInputs_quantity (q : σ.Quantity) : P.absentInputs (.quantity q) = ∅ := rfl

/-- Reduce absence at partial operations to a test on records. -/
@[simp] theorem mem_absentInputs_partial_iff (p : σ.Partial) (x) :
    x ∈ P.absentInputs (.partialOp p) ↔ .domain p x (.known ⟨false⟩) ∈ P.records := Iff.rfl

open Classical in
/-- Construction 18.5 reads a flag only when one of its signs is specified. -/
private noncomputable def readBit (pos neg : Prop) : Truth :=
  if pos then .yes else if neg then .no else .unknown

/-- The positive test suffices for a positive reading. -/
private theorem readBit_yes (pos neg : Prop) : readBit pos neg = .yes ↔ pos := by
  unfold readBit
  split_ifs <;> simp_all

/-- The negative test is used after checking the positive one. -/
private theorem readBit_no (pos neg : Prop) : readBit pos neg = .no ↔ ¬ pos ∧ neg := by
  unfold readBit
  split_ifs <;> simp_all

/-- A missing or slot-only flag stays unknown. -/
private theorem readBit_unknown (pos neg : Prop) :
    readBit pos neg = .unknown ↔ ¬ pos ∧ ¬ neg := by
  unfold readBit
  split_ifs <;> simp_all

/-- Compatibility of the two tests gives compatibility of the selected reading. -/
private theorem readBit_allows {pos neg q : Prop} (hp : pos → q) (hn : neg → ¬ q) :
    (readBit pos neg).Allows q := by
  unfold readBit
  split_ifs with h k
  · exact hp h
  · exact hn k
  · trivial

open Classical in
/-- Primitive table of Construction 18.5, indexed by the actual tuples of Part 1. -/
noncomputable def readings : Readings F where
  output e x :=
    if h : (P.recordedOutputs e x).Nonempty then .known h.choose
    else if x ∈ P.absentInputs e then .undefined else .unknown
  rel r x := readBit (.relation r x (.known ⟨true⟩) ∈ P.records)
    (.relation r x (.known ⟨false⟩) ∈ P.records)
  domain p x := readBit
    (.domain p x (.known ⟨true⟩) ∈ P.records ∨
      (∃ s, .output (.partialOp p) x s ∈ P.records) ∨
      ∃ y, .graph (.partialOp p) x y (.known ⟨true⟩) ∈ P.records)
    (.domain p x (.known ⟨false⟩) ∈ P.records)
  graph e x y := readBit (y ∈ P.recordedOutputs e x)
    (.graph e x y (.known ⟨false⟩) ∈ P.records ∨ x ∈ P.absentInputs e)

/-- Construction 18.5 is invariant under changes of the background alone. -/
theorem readings_eq_of_records_eq {Q : Presentation F} (h : P.records = Q.records) :
    P.readings = Q.readings := by
  cases P
  cases Q
  cases h
  rfl

/-- Either record for a concrete pair gives its Part 1 graph fact in every completion. -/
theorem graph_of_mem_recordedOutputs {w} (hw : w ∈ P.Comp) {e x y}
    (hy : y ∈ P.recordedOutputs e x) : w.model.Graph e x y := by
  rcases hy with ho | hg
  · exact (Entry.matches_output_iff w e x (.known y)).mp (hw.2 _ ho)
  · exact ((Entry.matches_graph_iff w e x y (.known ⟨true⟩)).mp (hw.2 _ hg)).mpr rfl

/-- A negative domain test excludes every pair by Definition 18.1. -/
theorem not_graph_of_mem_absentInputs {w} (hw : w ∈ P.Comp) {e x}
    (hx : x ∈ P.absentInputs e) (y) : ¬ w.model.Graph e x y := by
  cases e with
  | total _ | quantity _ => exact False.elim hx
  | partialOp p =>
    have hn := (Entry.undefined_iff w p x).mp (hw.2 _ hx) y
    exact fun hg => Bool.false_ne_true (hn.mp hg)

/-- The primitive step of Theorem 18.6 follows directly from Definition 18.1. -/
theorem agrees_readings {w} (hw : w ∈ P.Comp) : P.readings.Agrees w where
  output e x := by
    dsimp only [readings]
    split
    next h => exact (Estimate.known_iff _ _).mpr (P.graph_of_mem_recordedOutputs hw h.choose_spec)
    next =>
      split
      next hx => exact (Estimate.undefined_iff _).mpr (P.not_graph_of_mem_absentInputs hw hx)
      next => exact Estimate.unknown_correct _
  rel r x := by
    apply readBit_allows
    · exact fun h => (hw.2 _ h).mpr rfl
    · exact fun h hr => Bool.false_ne_true ((hw.2 _ h).mp hr)
  domain p x := by
    apply readBit_allows
    · rintro (hd | ⟨s, hs⟩ | ⟨y, hy⟩)
      · exact (hw.2 _ hd).mpr rfl
      · exact ((Entry.output_partial_iff w p x s).mp (hw.2 _ hs)).choose
      · exact (w.graph_laws.2.2 p).2.1 x y
          (P.graph_of_mem_recordedOutputs hw (e := .partialOp p) (x := x) (Or.inr hy))
    · exact fun h hd => Bool.false_ne_true ((hw.2 _ h).mp hd)
  graph e x y := by
    apply readBit_allows
    · exact P.graph_of_mem_recordedOutputs hw
    · rintro (hg | hx)
      · exact fun h => Bool.false_ne_true ((hw.2 _ hg).mp h)
      · exact P.not_graph_of_mem_absentInputs hw hx y

/-- A completion makes the positive pairs functional by (1.1), so the
chosen value in Construction 18.5 is exactly the recorded one. -/
theorem readings_output_known_iff (h : P.Comp.Nonempty) (e : Operation σ) (x y) :
    P.readings.output e x = .known y ↔ y ∈ P.recordedOutputs e x := by
  dsimp only [readings]
  split
  next hr =>
    rw [Estimate.known.injEq]
    refine ⟨fun he => he ▸ hr.choose_spec, fun hy => ?_⟩
    obtain ⟨w, hw⟩ := h
    exact w.model.graph_rightUnique e (P.graph_of_mem_recordedOutputs hw hr.choose_spec)
      (P.graph_of_mem_recordedOutputs hw hy)
  next hr =>
    exact iff_of_false (by split <;> simp) (fun hy => hr ⟨y, hy⟩)

section Output

variable (e : Operation σ) (x : Assignment F.carrier e.arity.inputs)

/-- A term lookup fails definitively only on an explicit absence. -/
theorem readings_output_undefined_iff :
    P.readings.output e x = .undefined ↔
      ¬ (P.recordedOutputs e x).Nonempty ∧ x ∈ P.absentInputs e := by
  dsimp only [readings]
  split_ifs <;> simp_all

/-- An output slot alone supplies no concrete value to Construction 18.5. -/
theorem readings_output_unknown_iff :
    P.readings.output e x = .unknown ↔
      ¬ (P.recordedOutputs e x).Nonempty ∧ x ∉ P.absentInputs e := by
  dsimp only [readings]
  split_ifs <;> simp_all

/-- A positive pair suffices without consulting other outputs at this input. -/
theorem readings_graph_yes_iff (y) :
    P.readings.graph e x y = .yes ↔ y ∈ P.recordedOutputs e x :=
  readBit_yes _ _

/-- Negative graph evidence can be local to the pair or exclude the input. -/
theorem readings_graph_no_iff (y) :
    P.readings.graph e x y = .no ↔ y ∉ P.recordedOutputs e x ∧
      (.graph e x y (.known ⟨false⟩) ∈ P.records ∨ x ∈ P.absentInputs e) :=
  readBit_no _ _

/-- Construction 18.5 leaves an unconfirmed pair unknown. -/
theorem readings_graph_unknown_iff (y) :
    P.readings.graph e x y = .unknown ↔ y ∉ P.recordedOutputs e x ∧
      .graph e x y (.known ⟨false⟩) ∉ P.records ∧ x ∉ P.absentInputs e := by
  rw [← not_or]
  exact readBit_unknown _ _

end Output

section Relation

variable (r : σ.Rel) (x : Assignment F.carrier (σ.relInputs r))

/-- Direct positive relation lookup of Construction 18.5. -/
theorem readings_rel_yes_iff :
    P.readings.rel r x = .yes ↔ .relation r x (.known ⟨true⟩) ∈ P.records :=
  readBit_yes _ _

/-- Direct negative relation lookup of Construction 18.5. -/
theorem readings_rel_no_iff :
    P.readings.rel r x = .no ↔ .relation r x (.known ⟨true⟩) ∉ P.records ∧
      .relation r x (.known ⟨false⟩) ∈ P.records :=
  readBit_no _ _

/-- Missing and slot-only relation bits have the same local effect. -/
theorem readings_rel_unknown_iff :
    P.readings.rel r x = .unknown ↔ .relation r x (.known ⟨true⟩) ∉ P.records ∧
      .relation r x (.known ⟨false⟩) ∉ P.records :=
  readBit_unknown _ _

end Relation

section Domain

variable (p : σ.Partial) (x : Assignment F.carrier (σ.partialArity p).inputs)

/-- Both output sources of Definition 18.1 confirm the domain, as does a positive pair. -/
theorem readings_domain_yes_iff :
    P.readings.domain p x = .yes ↔
      .domain p x (.known ⟨true⟩) ∈ P.records ∨
      (∃ s, .output (.partialOp p) x s ∈ P.records) ∨
      ∃ y, .graph (.partialOp p) x y (.known ⟨true⟩) ∈ P.records :=
  readBit_yes _ _

/-- After excluding positive evidence, the negative flag decides absence. -/
theorem readings_domain_no_iff :
    P.readings.domain p x = .no ↔ P.readings.domain p x ≠ .yes ∧
      .domain p x (.known ⟨false⟩) ∈ P.records := by
  rw [ne_eq, readings_domain_yes_iff]
  exact readBit_no _ _

/-- An unconfirmed domain bit permits neither definitive answer. -/
theorem readings_domain_unknown_iff :
    P.readings.domain p x = .unknown ↔ P.readings.domain p x ≠ .yes ∧
      .domain p x (.known ⟨false⟩) ∉ P.records := by
  rw [ne_eq, readings_domain_yes_iff]
  exact readBit_unknown _ _

end Domain

end SHIGURE.Observation.Presentation
