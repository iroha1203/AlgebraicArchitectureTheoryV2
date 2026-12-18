import Formal.SHIGURE.Part6.PartialPresentations.Conditional
import Formal.SHIGURE.Part6.PartialPresentations.LawExample

/-! # Conditional application on the two-element carrier (Definition 18.4)

## Implementation notes

Keep the presentation and the two constant completions of Example 18.2.
The designated input of `law` is fixed in every completion. To vary
applicability at a fixed assignment, `outputLaw` selects a graph entry
using a second variable for the proposed output. Adding that entry to the
presentation itself would discard the completions where the Law does
not apply. Both Laws test the same fixed point equation at zero.
-/

namespace SHIGURE.Observation.LawExample

/-- Definition 18.4 uses the nonempty fiber witnessed in Example 18.2. -/
theorem unknown_nonempty : unknown.Comp.Nonempty := ⟨_, mixed.1.1⟩

/-- API for the antecedent in Definition 18.4. The background of Example 18.2
determines the designated input independently of the slot. -/
theorem input_iff {w : World frame} (hw : w ∈ unknown.Comp)
    (x : Assignment frame.carrier [()]) : law.input.Holds w.model x ↔ x.head = 0 := by
  simp only [law, Formula.holds_atom, Atomic.holds_graph, Structure.graph_quantity_iff]
  have designation (u : Assignment frame.carrier []) : w.model.quantity () u = (0 : Fin 2) := by
    rw [Assignment.eq_empty u]
    exact ((mem_iff _ _).mp hw).1
  rw [designation, eq_comm]
  rfl

/-- API for the conclusion in Definition 18.4 at the distinguished input of Example 18.2. -/
theorem conclusion_zero_iff (w : World frame) :
    law.conclusion.Holds w.model zero ↔ w.total () zero = 0 :=
  w.model.graph_total_iff () zero (0 : Fin 2)

/-- Definition 18.4 gives certain application even with the unknown output of Example 18.2. -/
theorem applicability_zero : unknown.applicability law zero = some .yes :=
  (unknown.applicability_yes law zero unknown_nonempty).mpr fun _ hw =>
    (input_iff hw zero).mpr rfl

/-- The two completions of Example 18.2 give opposite answers to (18.2) at zero. -/
theorem value_zero :
    value unknown.Comp (fun w => law.conclusion.Holds w.model zero) = some .unknown := by
  apply (value_unknown unknown_nonempty _).mpr
  refine ⟨⟨_, mixed.1.1, (conclusion_zero_iff _).mpr rfl⟩, ⟨_, mixed.2.1, ?_⟩⟩
  exact fun h => (show (1 : Fin 2) ≠ 0 by decide) ((conclusion_zero_iff _).mp h)

/-- In Definition 18.4 every completion applies at zero, preserving the uncertainty of (18.2). -/
theorem conclusionValue_zero : unknown.conclusionValue law zero = some .unknown := by
  rw [unknown.conclusionValue_of_applicability_yes law zero unknown_nonempty applicability_zero]
  exact value_zero

/-- Definition 18.4 distinguishes a violation from a successful application
using the same two completions as Example 18.2. -/
theorem violations_zero :
    constant 1 ∈ unknown.violations law zero ∧ constant 0 ∉ unknown.violations law zero := by
  rw [unknown.mem_violations, unknown.mem_violations]
  refine ⟨⟨mixed.2.1, (input_iff mixed.2.1 zero).mpr rfl, ?_⟩,
    fun h => h.2.2 ((conclusion_zero_iff _).mpr rfl)⟩
  exact fun h => (show (1 : Fin 2) ≠ 0 by decide) ((conclusion_zero_iff _).mp h)

/-- The other input for the same Law and carrier in Definition 18.4. -/
def one : Assignment frame.carrier [()] := Assignment.cons 1 .empty

/-- The designation in Example 18.2 excludes one in every completion of Definition 18.4. -/
theorem applicability_one : unknown.applicability law one = some .no :=
  (unknown.applicability_no law one unknown_nonempty).mpr fun _ hw h =>
    (show (1 : Fin 2) ≠ 0 by decide) ((input_iff hw one).mp h)

/-- Definition 18.4 leaves the conclusion unevaluated at one on a consistent presentation. -/
theorem conclusionValue_one : unknown.conclusionValue law one = none :=
  (unknown.conclusionValue_none_iff law one unknown_nonempty).mpr applicability_one

/-- In Definition 18.4 the zero map fails the conclusion at one. Since the
antecedent is false there, even this completion produces no violation. -/
theorem violations_one :
    (constant 0 ∈ unknown.Comp ∧ ¬ law.conclusion.Holds (constant 0).model one) ∧
    unknown.violations law one = ∅ := by
  refine ⟨⟨mixed.1.1, ?_⟩, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro h
    exact (show (0 : Fin 2) ≠ 1 by decide)
      (((constant 0).model.graph_total_iff () one (1 : Fin 2)).mp h)
  intro w hw
  obtain ⟨hc, ha, _⟩ := (unknown.mem_violations law one w).mp hw
  exact (unknown.applicability_no law one unknown_nonempty).mp applicability_one w hc ha

/-- For mixed application in Definition 18.4, test f(x) = y before requiring f(x) = x.
The assignment lists y first, followed by x. -/
def outputLaw : Law sig where
  context := [(), ()]
  input := .atom (.graph (.total ()) (fun i => .there i) .here)
  conclusion := .atom (.graph (.total ()) (fun i => .there i) (.there .here))

/-- API for the graph antecedent of `outputLaw` in Definition 18.4 at x = 0. -/
theorem outputLaw_input_iff (w : World frame) (y : Fin 2) :
    outputLaw.input.Holds w.model (.cons y zero) ↔ w.total () zero = y :=
  w.model.graph_total_iff () zero y

/-- API identifying the two Laws' conclusions at zero in Definition 18.4. -/
theorem outputLaw_conclusion_iff (w : World frame) (y : Fin 2) :
    outputLaw.conclusion.Holds w.model (.cons y zero) ↔ law.conclusion.Holds w.model zero :=
  Iff.rfl

/-- For either proposed bit the constant map realizes an application in Definition 18.4. -/
theorem outputLaw_applicable_nonempty (y : Fin 2) :
    (unknown.applicable outputLaw (.cons y zero)).Nonempty :=
  ⟨constant y, (unknown.mem_applicable _ _ _).mpr
    ⟨(mem_iff _ _).mpr ⟨rfl, rfl⟩, (outputLaw_input_iff _ _).mpr rfl⟩⟩

/-- For each fixed proposal the other constant completion witnesses nonapplication.
Thus both assignments give mixed application in Definition 18.4. -/
theorem outputLaw_applicability (y : Fin 2) :
    unknown.applicability outputLaw (.cons y zero) = some .unknown := by
  obtain ⟨w, hw⟩ := outputLaw_applicable_nonempty y
  obtain ⟨z, hz⟩ := (show ∀ y : Fin 2, ∃ z : Fin 2, z ≠ y by decide) y
  apply (unknown.applicability_unknown _ _ unknown_nonempty).mpr
  exact ⟨⟨w, (unknown.mem_applicable _ _ _).mp hw⟩,
    ⟨constant z, (mem_iff _ _).mpr ⟨rfl, rfl⟩, fun h => hz ((outputLaw_input_iff _ _).mp h)⟩⟩

/-- The conclusion with value `unknown` on the whole fiber becomes certain on each
nonempty applicable family of Definition 18.4, with opposite answers for the two bits. -/
theorem outputLaw_conclusionValue (y : Fin 2) :
    unknown.conclusionValue outputLaw (.cons y zero) = some (if y = 0 then .yes else .no) := by
  have test (w : World frame) (hw : w ∈ unknown.applicable outputLaw (.cons y zero)) :
      outputLaw.conclusion.Holds w.model (.cons y zero) ↔ y = 0 := by
    have hy := (outputLaw_input_iff w y).mp ((unknown.mem_applicable _ _ _).mp hw).2
    rw [outputLaw_conclusion_iff, conclusion_zero_iff, hy]
  split
  next h =>
    exact (unknown.conclusionValue_yes _ _ (outputLaw_applicable_nonempty y)).mpr
      fun w hw => (test w hw).mpr h
  next h =>
    exact (unknown.conclusionValue_no _ _ (outputLaw_applicable_nonempty y)).mpr
      fun w hw hc => h ((test w hw).mp hc)

end SHIGURE.Observation.LawExample
