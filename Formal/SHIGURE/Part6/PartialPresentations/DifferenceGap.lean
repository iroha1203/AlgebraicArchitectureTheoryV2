import Formal.SHIGURE.Part6.PartialPresentations.Kleene

/-! # The same unobserved value twice (Example 18.7(1))

## Implementation notes

The input sort is Fin 2, while subtraction takes values in the integers.
The slot is read by a nullary quantity. The subtraction table is specified
at every input. Thus the uncertainty arises from the repeated operand
even with complete data for the operation itself.
-/

namespace SHIGURE.Observation.DifferenceGap

/-- A two-input subtraction and the single unobserved quantity. -/
abbrev sig : Signature.{0} where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity := fun _ => ⟨[false, false], true⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := fun _ => ⟨[], false⟩

/-- The bit and integer sorts, with one bit-valued name. -/
abbrev frame : Frame sig :=
  ⟨fun b => if b then ℤ else Fin 2, Set.univ, Unit, fun _ => Fin 2⟩

/-- Read the bits as integers before subtracting. -/
def sub (x : Assignment frame.carrier [false, false]) : ℤ :=
  ((x.head : Fin 2).val : ℤ) - ((x.tail.head : Fin 2).val : ℤ)

/-- Known subtraction outputs and a slot for ξ. -/
def presentation : Presentation frame :=
  ⟨Set.univ, {e | e = .output (.quantity ()) .empty (.slot () rfl) ∨
    ∃ x, e = .output (.total ()) x (.known (sub x))}⟩

/-- The two kinds of entries constrain precisely these primitive values. -/
theorem mem_iff (w : World frame) :
    w ∈ presentation.Comp ↔ w.quantity () .empty = w.slot () ∧ ∀ x, w.total () x = sub x := by
  rw [Presentation.mem_comp]
  constructor
  · intro h
    exact ⟨(w.model.graph_quantity_iff _ _ _).mp (h.2 _ (.inl rfl)),
      fun x => (w.model.graph_total_iff _ _ _).mp (h.2 _ (.inr ⟨x, rfl⟩))⟩
  · rintro ⟨ha, hb⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro _ (rfl | ⟨x, rfl⟩)
    · exact (w.model.graph_quantity_iff _ _ _).mpr ha
    · exact (w.model.graph_total_iff _ _ _).mpr (hb x)

/-- Both zero and one are genuine choices for ξ. -/
theorem realizes (a : Fin 2) : ∃ w ∈ presentation.Comp, w.slot () = a :=
  let w : World frame := ⟨fun _ => sub, (fun i => nomatch i), (fun i => nomatch i),
    fun _ _ => a, fun _ => a⟩
  ⟨w, (mem_iff w).mpr ⟨rfl, fun _ => rfl⟩, rfl⟩

/-- Consistency before any observation of ξ. -/
theorem nonempty : presentation.Comp.Nonempty := (realizes 0).imp fun _ h => h.1

/-- The known integer against which the difference is compared. -/
def input : Assignment frame.carrier [true] := .cons (0 : ℤ) .empty

/-- The nullary reading, in the context of the known zero. -/
def xi : Term sig [true] false := .app (.quantity ()) (@Term.argsNil sig [true])

/-- Reusing exactly the same term supplies both arguments. -/
def operands : Arguments sig [true] [false, false] :=
  Term.argsCons xi (Term.argsCons xi (@Term.argsNil sig [true]))

/-- The single atom of Example 18.7(1). -/
def atom : TermAtom sig [true] := .eq (.app (.total ()) operands) (.var .here)

/-- Every subtraction output is actually known to the local evaluator. -/
theorem sub_known (x) : presentation.readings.output (.total ()) x = .known (sub x) :=
  (presentation.readings_output_known_iff nonempty _ _ _).mpr
    ((presentation.mem_recordedOutputs_iff _ _ _).mpr (.inl (.inr ⟨x, rfl⟩)))

/-- There is no literal value for the nullary quantity. -/
theorem xi_unknown : presentation.readings.term xi input = .unknown := by
  rw [xi, Readings.term_app, (Estimates.known_iff _ .empty).mpr (fun i => nomatch i)]
  change presentation.readings.output (.quantity ()) .empty = .unknown
  rw [Presentation.readings_output_unknown_iff, Presentation.not_recordedOutputs_nonempty_iff]
  simp [presentation]

/-- No term occurrence is undefined and neither argument is known. -/
theorem operands_unknown :
    Estimates.collect (X := frame.carrier)
      (fun i => presentation.readings.term (operands i) input) = .unknown := by
  have hu : ∀ {s} (i : Var [false, false] s),
      presentation.readings.term (operands i) input = .unknown := by
    intro s i
    cases i with
    | here => exact xi_unknown
    | there j =>
      cases j with
      | here => exact xi_unknown
      | there k => exact nomatch k
  cases h : Estimates.collect (X := frame.carrier)
      (fun i => presentation.readings.term (operands i) input) with
  | unknown => rfl
  | known x => exact absurd ((Estimates.known_iff _ _).mp h .here) (by rw [hu]; simp)
  | undefined =>
    obtain ⟨_, i, hi⟩ := (Estimates.undefined_iff _).mp h
    exact absurd hi (by rw [hu]; simp)

/-- The graph evaluation of the atom holds at every completion. -/
theorem holds {w : World frame} (hw : w ∈ presentation.Comp) : atom.Holds w input := by
  obtain ⟨hv, hs⟩ := (mem_iff w).mp hw
  let a := w.slot ()
  let xs : Assignment frame.carrier [false, false] := .cons a (.cons a .empty)
  have hx : xi.Evaluates w.model input a :=
    ⟨.empty, (fun i => nomatch i), (w.model.graph_quantity_iff _ _ _).mpr hv⟩
  refine ⟨(0 : ℤ), ⟨xs, ?_, (w.model.graph_total_iff _ _ _).mpr ?_⟩, (0 : ℤ), rfl, rfl⟩
  · intro s i
    cases i with
    | here => exact hx
    | there j =>
      cases j with
      | here => exact hx
      | there k => exact nomatch k
  · change w.total () xs = (0 : ℤ)
    rw [hs]
    exact Int.sub_self ((a : Fin 2).val : ℤ)

/-- A single atomic leaf can already defeat completeness in Theorem 18.8. -/
theorem difference_gap :
    atom.eval presentation.readings input = .unknown ∧
    value presentation.Comp (fun w => atom.Holds w input) = some .yes := by
  refine ⟨?_, (value_yes nonempty _).mpr fun _ hw => holds hw⟩
  erw [atom, TermAtom.eval, Readings.term_app, operands_unknown]
  rfl

end SHIGURE.Observation.DifferenceGap
