import Formal.SHIGURE.Part6.PartialPresentations.Kleene

/-! # Correlation of the two graph entries of a total operation (Example 18.7(3))

## Implementation notes

The input and output have distinct sorts, labelled by `false` and `true`.
The fixed assignment of Construction 18.5 supplies the three parameters
`0, 1, *`. Adding constant symbols for them would require separate records
to fix their interpretation. The empty record set leaves both graph bits
unobserved. Using a total symbol gives (1.1) in every world, whereas two
independent Boolean relations would also allow both entries to be false.
-/

namespace SHIGURE.Observation.GraphGap

/-- The only symbol in Example 18.7(3) is the unary total operation f. -/
abbrev sig : Signature.{0} where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[false], true⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Both carriers in Example 18.7(3) are fixed across the completion family. -/
abbrev frame : Frame sig where
  carrier := fun s => if s then Fin 2 else Unit
  fixed := Set.univ
  Slot := Empty
  Value := Empty.elim

/-- No record or additional background constraint selects the value of f. -/
def P : Presentation frame := ⟨Set.univ, ∅⟩

/-- A concrete completion candidate of Example 18.7(3) for either output. -/
def candidate (y : Fin 2) : World frame where
  total := fun _ _ => y
  relation := fun r => nomatch r
  partialOp := fun p => nomatch p
  quantity := fun q => nomatch q
  slot := fun i => nomatch i

/-- Every candidate satisfies the empty records of Definition 18.1. -/
theorem candidate_mem (y : Fin 2) : candidate y ∈ P.Comp := by
  simp [Presentation.mem_comp, P]

/-- The input tuple at which both graph entries are tested. -/
def star : Assignment frame.carrier [false] := .cons () .empty

/-- The fixed input of Definition 18.4 names both output candidates and the input. -/
def γ : Assignment frame.carrier [true, true, false] :=
  .cons (0 : Fin 2) (.cons (1 : Fin 2) star)

/-- Read the input parameter past the two output parameters in Example 18.7(3). -/
def args : Arguments sig [true, true, false] [false] :=
  fun i => .var (.there (.there i))

/-- Select the position of the requested output in the fixed context. -/
def output (y : Fin 2) : Var [true, true, false] true :=
  if y = 0 then .here else .there .here

/-- The two output parameters exhaust the codomain of Example 18.7(3). -/
private theorem cases2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-- The variable selected by `output` denotes the specified element at γ. -/
theorem read_output (y : Fin 2) : γ (output y) = y := by
  rcases cases2 y with rfl | rfl <;> rfl

/-- The graph atom G_f(*,y) in the syntax of Construction 18.5. -/
def graph (y : Fin 2) : KFormula sig [true, true, false] :=
  .atom (.graph (.total ()) args (.var (output y)))

/-- The disjunction of Example 18.7(3), with a shared argument tuple. -/
def formula : KFormula sig [true, true, false] := .disj (graph 0) (graph 1)

/-- Classical graph expansion at γ tests exactly the corresponding Part 1 pair. -/
theorem holds_graph_iff (w : World frame) (y : Fin 2) :
    (graph y).Holds w γ ↔ w.total () star = y := by
  change (∃ x, Arguments.Evaluates args w γ x ∧
    ∃ z, γ (output y) = z ∧ w.model.Graph (.total ()) x z) ↔ _
  rw [read_output]
  have h : Arguments.Evaluates args w γ star := fun i => rfl
  constructor
  · rintro ⟨x, hx, _, rfl, hg⟩
    rw [Arguments.unique args w γ x star hx h] at hg
    exact (w.model.graph_total_iff _ _ _).mp hg
  · exact fun he => ⟨star, h, y, rfl, (w.model.graph_total_iff _ _ _).mpr he⟩

/-- Both graph entries are individually realizable and refutable in Example 18.7(3). -/
theorem value_graph (y : Fin 2) :
    value P.Comp (fun w => (graph y).Holds w γ) = some .unknown := by
  have other : ∀ i : Fin 2, ∃ j : Fin 2, j ≠ i := by decide
  obtain ⟨z, hz⟩ := other y
  rw [value_unknown ⟨_, candidate_mem y⟩]
  exact ⟨⟨_, candidate_mem y, (holds_graph_iff _ _).mpr rfl⟩,
    ⟨_, candidate_mem z, fun h => hz ((holds_graph_iff _ _).mp h)⟩⟩

/-- Totality and functionality in (1.1) make exactly one graph atom true. -/
theorem existsUnique_graph (w : World frame) : ∃! y : Fin 2, (graph y).Holds w γ :=
  ⟨w.total () star, (holds_graph_iff _ _).mpr rfl,
    fun _ h => ((holds_graph_iff _ _).mp h).symm⟩

/-- Both arguments are known, so Construction 18.5 consults the missing graph bit. -/
theorem eval_graph (y : Fin 2) : (graph y).eval P.readings γ = .unknown := by
  have ha : P.readings.args args γ = .known star :=
    (Estimates.known_iff _ star).mpr (fun i => rfl)
  change (P.readings.args args γ).pair (.known (γ (output y)))
    (P.readings.graph (.total ())) = .unknown
  rw [ha, read_output]
  apply (P.readings_graph_unknown_iff (.total ()) star y).mpr
  rw [P.mem_recordedOutputs_iff (.total ()) star y]
  simp [P]

/-- Example 18.7(3). Strong Kleene disjunction loses the correlation imposed by (1.1). -/
theorem gap :
    P.Comp.Nonempty ∧ formula.eval P.readings γ = .unknown ∧
      value P.Comp (fun w => formula.Holds w γ) = some .yes := by
  have h : P.Comp.Nonempty := ⟨_, candidate_mem 0⟩
  refine ⟨h, ?_, (value_yes h _).mpr ?_⟩
  · rw [formula, KFormula.eval, eval_graph, eval_graph]
    rfl
  · intro w _
    obtain ⟨y, hy, _⟩ := existsUnique_graph w
    rcases cases2 y with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy

end SHIGURE.Observation.GraphGap
