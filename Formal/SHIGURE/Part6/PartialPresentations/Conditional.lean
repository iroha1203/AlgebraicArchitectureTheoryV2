import Formal.SHIGURE.Part6.PartialPresentations.Supervaluation
import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Conditional application at a fixed input (Definition 18.4)

## Implementation notes

Each world interprets the same assignment on the carriers of the frame.
Supervaluing the implication alone would conflate a false antecedent with a
successful application. We therefore keep the antecedent value on the full
fiber and the conclusion value on the restriction by the Part 1 input set.
The former is absent exactly for inconsistent data. The latter is also
absent when the Law never applies. Sets of worlds retain the witnesses
to application and violation, including their slot assignments.
-/

namespace SHIGURE.Observation.Presentation

universe u

variable {σ : Signature.{u}} {F : Frame σ} (P : Presentation F)
  (law : Law σ) (γ : Assignment F.carrier law.context)

/-- Definition 18.4 classifies the input by the antecedent across all completions. -/
noncomputable def applicability : Option Truth :=
  value P.Comp (fun w => law.input.Holds w.model γ)

/-- In Definition 18.4 only the absence of structural completions prevents classification. -/
theorem applicability_none : P.applicability law γ = none ↔ ¬ P.Comp.Nonempty :=
  value_none _ _

/-- On the nonempty fiber of Definition 18.4 every completion admits this input. -/
theorem applicability_yes (h : P.Comp.Nonempty) :
    P.applicability law γ = some .yes ↔ ∀ w ∈ P.Comp, law.input.Holds w.model γ :=
  value_yes h _

/-- On the nonempty fiber of Definition 18.4 every completion excludes this input. -/
theorem applicability_no (h : P.Comp.Nonempty) :
    P.applicability law γ = some .no ↔ ∀ w ∈ P.Comp, ¬ law.input.Holds w.model γ :=
  value_no h _

/-- Mixed application in Definition 18.4 supplies witnesses of both kinds at the same input. -/
theorem applicability_unknown (h : P.Comp.Nonempty) :
    P.applicability law γ = some .unknown ↔
      (∃ w ∈ P.Comp, law.input.Holds w.model γ) ∧ ∃ w ∈ P.Comp, ¬ law.input.Holds w.model γ :=
  value_unknown h _

/-- The subfamily of Definition 18.4 on which the conclusion is required. -/
def applicable : Set (World F) :=
  {w ∈ P.Comp | γ ∈ law.inputSet w.model}

/-- Read membership of the applicable family using the antecedent formula of Part 1. -/
theorem mem_applicable (w : World F) :
    w ∈ P.applicable law γ ↔ w ∈ P.Comp ∧ law.input.Holds w.model γ :=
  and_congr_right fun _ => law.mem_inputSet_iff w.model γ

/-- In Definition 18.4 certain application retains the full nonempty fiber.
This identifies the family used for the conclusion in Proposition 19.2. -/
theorem applicable_eq_comp_iff (h : P.Comp.Nonempty) :
    P.applicable law γ = P.Comp ↔ P.applicability law γ = some .yes := by
  rw [P.applicability_yes law γ h]
  constructor
  · intro he w hw
    exact ((P.mem_applicable law γ w).mp (he.symm ▸ hw)).2
  · intro ha
    ext w
    rw [P.mem_applicable]
    exact ⟨And.left, fun hw => ⟨hw, ha w hw⟩⟩

/-- Definition 18.4 evaluates the conclusion only on the applicable subfamily. -/
noncomputable def conclusionValue : Option Truth :=
  value (P.applicable law γ) (fun w => law.conclusion.Holds w.model γ)

/-- Definition 18.4 leaves the conclusion unevaluated for an empty restriction. -/
theorem conclusionValue_none :
    P.conclusionValue law γ = none ↔ ¬ (P.applicable law γ).Nonempty :=
  value_none _ _

/-- For consistent input in Definition 18.4, a missing conclusion means certain inapplicability. -/
theorem conclusionValue_none_iff (h : P.Comp.Nonempty) :
    P.conclusionValue law γ = none ↔ P.applicability law γ = some .no := by
  rw [P.conclusionValue_none, P.applicability_no law γ h]
  exact ⟨fun hn w hw ha => hn ⟨w, (P.mem_applicable law γ w).mpr ⟨hw, ha⟩⟩,
    fun hn ⟨w, hw⟩ => by
      obtain ⟨hc, ha⟩ := (P.mem_applicable law γ w).mp hw
      exact hn w hc ha⟩

/-- With certain application on the nonempty fiber of Definition 18.4, Proposition 19.2
can use ordinary supervaluation of the conclusion before and after adding records. -/
theorem conclusionValue_of_applicability_yes (h : P.Comp.Nonempty)
    (hy : P.applicability law γ = some .yes) :
    P.conclusionValue law γ = value P.Comp (fun w => law.conclusion.Holds w.model γ) := by
  rw [conclusionValue, (P.applicable_eq_comp_iff law γ h).mpr hy]

/-- Certain success in Definition 18.4 requires a nonempty family of applications. -/
theorem conclusionValue_yes (ha : (P.applicable law γ).Nonempty) :
    P.conclusionValue law γ = some .yes ↔
      ∀ w ∈ P.applicable law γ, law.conclusion.Holds w.model γ :=
  value_yes ha _

/-- Certain failure in Definition 18.4 quantifies over exactly the applicable completions. -/
theorem conclusionValue_no (ha : (P.applicable law γ).Nonempty) :
    P.conclusionValue law γ = some .no ↔
      ∀ w ∈ P.applicable law γ, ¬ law.conclusion.Holds w.model γ :=
  value_no ha _

/-- Both outcomes in Definition 18.4 must occur among actual applications. -/
theorem conclusionValue_unknown (ha : (P.applicable law γ).Nonempty) :
    P.conclusionValue law γ = some .unknown ↔
      (∃ w ∈ P.applicable law γ, law.conclusion.Holds w.model γ) ∧
      ∃ w ∈ P.applicable law γ, ¬ law.conclusion.Holds w.model γ :=
  value_unknown ha _

/-- The violating completions of Definition 18.4 at the specified assignment. -/
def violations : Set (World F) :=
  {w ∈ P.applicable law γ | ¬ law.conclusion.Holds w.model γ}

/-- The antecedent and the failed conclusion of Definition 18.4 concern a single world. -/
theorem mem_violations (w : World F) :
    w ∈ P.violations law γ ↔
      w ∈ P.Comp ∧ law.input.Holds w.model γ ∧ ¬ law.conclusion.Holds w.model γ := by
  rw [violations, Set.mem_setOf_eq, P.mem_applicable, and_assoc]

/-- Across all inputs, absence of violations recovers the Part 1 semantics of the whole Law. -/
theorem forall_holds_iff_violations_empty :
    (∀ w ∈ P.Comp, law.Holds w.model) ↔ ∀ γ, P.violations law γ = ∅ := by
  simp only [Law.holds_iff, Set.eq_empty_iff_forall_notMem, P.mem_violations]
  constructor
  · exact fun h γ w ⟨hw, ha, hn⟩ => hn (h w hw γ ha)
  · exact fun h w hw γ ha => Classical.byContradiction fun hn => h γ w ⟨hw, ha, hn⟩

end SHIGURE.Observation.Presentation
