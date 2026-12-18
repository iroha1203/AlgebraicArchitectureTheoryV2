import Formal.SHIGURE.Part6.PartialPresentations.Kleene

/-! # A witness depending on the completion (Example 18.7(2))

## Implementation notes

A nullary quantity names ξ in the Part 1 syntax. Its sole output record
refers to a slot of Definition 18.1. Making ξ a second free variable would
give it a known value in every input assignment of Construction 18.5.
Only x is bound, so the two instances compare against the same unknown ξ.
-/

namespace SHIGURE.Observation.QuantifierGap

/-- The signature of Example 18.7(2) with one nullary quantity. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := fun _ => ⟨[], ()⟩

/-- The fixed carrier and slot range are both the two-element set of Example 18.7. -/
abbrev frame : Frame sig := ⟨fun _ => Fin 2, Set.univ, Unit, fun _ => Fin 2⟩

/-- The record names the slot without specifying either of its values. -/
def presentation : Presentation frame :=
  ⟨Set.univ, {.output (.quantity ()) .empty (.slot () rfl)}⟩

/-- In Definition 18.1 the record ties the quantity to the slot in each completion. -/
theorem mem_comp_iff (w : World frame) :
    w ∈ presentation.Comp ↔ w.quantity () .empty = w.slot () := by
  rw [Presentation.mem_comp]
  simp only [presentation, Set.mem_univ, true_and, Set.mem_singleton_iff, forall_eq]
  exact w.model.graph_quantity_iff _ _ _

/-- Both choices in Example 18.7(2) extend to actual completions. -/
theorem realizes (a : Fin 2) : ∃ w ∈ presentation.Comp, w.slot () = a := by
  let w : World frame := {
    total := fun f => nomatch f
    relation := fun r => nomatch r
    partialOp := fun p => nomatch p
    quantity := fun _ _ => a
    slot := fun _ => a }
  exact ⟨w, (mem_comp_iff w).mpr rfl, rfl⟩

/-- The choice zero supplies the consistency condition of Definition 18.4. -/
theorem comp_nonempty : presentation.Comp.Nonempty := by
  obtain ⟨w, hw, _⟩ := realizes 0
  exact ⟨w, hw⟩

/-- The constant term ξ in the context of the bound variable x. -/
def xi : Term sig [()] () := .app (.quantity ()) (@Term.argsNil sig [()])

/-- The comparison x = ξ before quantification in Example 18.7(2). -/
def comparison : KFormula sig [()] := .atom (.eq (.var .here) xi)

/-- The existential sentence of Example 18.7(2). -/
def sentence : KFormula sig [] := .ex comparison

/-- The empty argument tuple is known, but the record gives no literal output. -/
theorem term_xi (γ : Assignment frame.carrier [()]) :
    presentation.readings.term xi γ = .unknown := by
  rw [xi, Readings.term_app, (Estimates.known_iff _ .empty).mpr (fun i => nomatch i)]
  change presentation.readings.output (.quantity ()) .empty = .unknown
  rw [Presentation.readings_output_unknown_iff, Presentation.not_recordedOutputs_nonempty_iff]
  simp [presentation]

/-- Construction 18.5 leaves each comparison undecided, for both inputs. -/
theorem eval_comparison (x : Fin 2) :
    comparison.eval presentation.readings (.cons x .empty) = .unknown := by
  rw [comparison, KFormula.eval, TermAtom.eval, term_xi]
  rfl

/-- In any completion the graph expansion of x = ξ tests the assigned slot value. -/
theorem holds_comparison_iff {w : World frame} (hw : w ∈ presentation.Comp) (x : Fin 2) :
    comparison.Holds w (.cons x .empty) ↔ x = w.slot () := by
  have hξ : xi.Evaluates w.model (.cons x .empty) (w.slot ()) :=
    ⟨.empty, (fun i => nomatch i), (w.model.graph_quantity_iff _ _ _).mpr ((mem_comp_iff w).mp hw)⟩
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact (show x = a from ha).trans (hab.trans (xi.evaluates_unique w.model _ hb hξ))
  · exact fun h => ⟨x, rfl, w.slot (), hξ, h⟩

/-- Even the supervaluation of each fixed comparison is unknown in Example 18.7(2). -/
theorem value_comparison (x : Fin 2) :
    value presentation.Comp (fun w => comparison.Holds w (.cons x .empty)) = some .unknown := by
  have other : ∀ a : Fin 2, ∃ b : Fin 2, b ≠ a := by decide
  obtain ⟨y, hy⟩ := other x
  obtain ⟨w, hw, hx⟩ := realizes x
  obtain ⟨v, hv, he⟩ := realizes y
  exact (value_unknown comp_nonempty _).mpr
    ⟨⟨w, hw, (holds_comparison_iff hw x).mpr hx.symm⟩,
      ⟨v, hv, fun h => hy (he.symm.trans ((holds_comparison_iff hv x).mp h).symm)⟩⟩

/-- Example 18.7(2). Quantification loses the correlation, while each completion
provides its own witness by reading the slot. -/
theorem quantifier_gap :
    sentence.eval presentation.readings .empty = .unknown ∧
    value presentation.Comp (fun w => sentence.Holds w .empty) = some .yes := by
  constructor
  · rw [sentence, KFormula.eval]
    exact Truth.any_unknown _ eval_comparison
  · apply (value_yes comp_nonempty _).mpr
    intro w hw
    exact ⟨w.slot (), (holds_comparison_iff hw _).mpr rfl⟩

end SHIGURE.Observation.QuantifierGap
