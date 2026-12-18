import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion
import Formal.SHIGURE.Part1.Laws

/-! # Nonconformance is different from inconsistent input (Example 18.2)

## Implementation notes

A nullary quantity designates zero. The input of the Part 1 Law selects
exactly its graph, so the sequent says f(0) = 0 and puts no condition on
f(1). The background fixes the designation alone. A slot is used for the
unobserved output and is read from the very same world as the operation.
-/

namespace SHIGURE.Observation.LawExample

/-- One total endomorphism and the name of the distinguished input. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity := fun _ => ⟨[()], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := fun _ => ⟨[], ()⟩

/-- The two-element carrier and one name for an unobserved bit. -/
abbrev frame : Frame sig := ⟨fun _ => Fin 2, Set.univ, Unit, fun _ => Fin 2⟩

/-- The tuple consisting of the input zero. -/
def zero : Assignment frame.carrier [()] := Assignment.cons 0 .empty

/-- The Law to evaluate, with a single universally bound input. -/
def law : Law sig where
  context := [()]
  input := .atom (.graph (.quantity ()) (fun i => nomatch i) .here)
  conclusion := .atom (.graph (.total ()) (fun i => i) .here)

/-- Record f(0) using a literal value or a named slot. -/
def entry (y : Source frame (Fin 2)) : Entry frame := .output (.total ()) zero y

/-- Structural completions only fix the zero symbol and the indicated output. -/
def presentation (y : Source frame (Fin 2)) : Presentation frame :=
  ⟨{w | w.quantity () .empty = 0}, {entry y}⟩

/-- The two constant maps realize the two possible slot values. -/
def constant (a : Fin 2) : World frame where
  total := fun _ _ => a
  relation := fun r => nomatch r
  partialOp := fun p => nomatch p
  quantity := fun _ _ => 0
  slot := fun _ => a

/-- Evaluate the Law on precisely the designated input. -/
theorem law_iff {w : World frame} (h : w.quantity () .empty = 0) :
    law.Holds w.model ↔ w.total () zero = 0 := by
  rw [Law.holds_iff]
  simp only [law, Formula.holds_atom, Atomic.holds_graph, Structure.graph_quantity_iff,
    Structure.graph_total_iff, Assignment.pull_id]
  have er (u : Assignment frame.carrier []) : w.model.quantity () u = (0 : Fin 2) := by
    rw [Assignment.eq_empty u]
    exact h
  constructor
  · intro hl
    apply hl zero
    exact er _
  · intro ht x hx
    rw [er] at hx
    have he : x.head = (0 : Fin 2) := hx.symm
    have e : x = zero := by
      rw [← x.cons_head_tail, he, Assignment.eq_empty x.tail]
      rfl
    rw [e]
    exact ht

/-- The graph record on a candidate fixes its actual output. -/
theorem matches_iff (w : World frame) (y) :
    Entry.Matches w (entry y) ↔ w.total () zero = y.read w :=
  w.model.graph_total_iff _ _ _

/-- The two structural constraints after reading all occurrences. -/
theorem mem_iff (w : World frame) (y) :
    w ∈ (presentation y).Comp ↔ w.quantity () .empty = 0 ∧ w.total () zero = y.read w := by
  rw [Presentation.mem_comp, ← matches_iff]
  simp only [presentation, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]

/-- The observed value one is consistent but falsifies the Law in every completion. -/
theorem observed :
    (presentation (.known 1)).Comp.Nonempty ∧
    ∀ w ∈ (presentation (.known 1)).Comp, ¬ law.Holds w.model := by
  refine ⟨⟨constant 1, (mem_iff _ _).mpr ⟨rfl, rfl⟩⟩, fun w hw hl => ?_⟩
  obtain ⟨h, he⟩ := (mem_iff _ _).mp hw
  exact (show (1 : Fin 2) ≠ 0 by decide) (he.symm.trans ((law_iff h).mp hl))

/-- Illegitimately filtering by the Law turns this nonempty family into the empty set. -/
theorem filtered_empty :
    {w ∈ (presentation (.known 1)).Comp | law.Holds w.model} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun w hw => observed.2 w hw.1 hw.2

/-- A single shared output name with neither of its values specified. -/
def unknown : Presentation frame := presentation (.slot () rfl)

/-- The unobserved output allows both truth values. -/
theorem mixed :
    (constant 0 ∈ unknown.Comp ∧ law.Holds (constant 0).model) ∧
    (constant 1 ∈ unknown.Comp ∧ ¬ law.Holds (constant 1).model) := by
  exact ⟨⟨(mem_iff _ _).mpr ⟨rfl, rfl⟩, (law_iff (w := constant 0) rfl).mpr rfl⟩,
    ⟨(mem_iff _ _).mpr ⟨rfl, rfl⟩, fun h => (show (1 : Fin 2) ≠ 0 by decide)
      ((law_iff (w := constant 1) rfl).mp h)⟩⟩

/-- After filtering the second example, the remaining nonempty family suggests certainty. -/
theorem filtered_true :
    let s := {w ∈ unknown.Comp | law.Holds w.model}
    s.Nonempty ∧ ∀ w ∈ s, law.Holds w.model :=
  ⟨⟨_, mixed.1⟩, fun _ h => h.2⟩

end SHIGURE.Observation.LawExample
