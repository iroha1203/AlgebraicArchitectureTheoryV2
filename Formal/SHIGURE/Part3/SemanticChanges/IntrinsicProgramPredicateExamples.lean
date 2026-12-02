import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicIdentityPrograms
import Formal.SHIGURE.Part3.SemanticChanges.NativeCartesianInputs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Acceptance and rejection of original program readouts

One Boolean model has a unary identity, a nowhere-defined unary primitive, and
an empty unary relation. The ordered convention evaluates on actual assignments
and supplies no structural deletion. These declarations test the exact
readout judgments and the types carrying their formation proofs.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic.ProgramPredicateExamples

open ProgramTerm WrittenStage

/-- All three declared symbols have the same unary input. -/
private def signature : Signature where
  SortType := Unit
  Total := Unit
  Partial := Unit
  Rel := Unit
  Quantity := Empty
  totalArity _ := ⟨[()], ()⟩
  partialArity _ := ⟨[()], ()⟩
  relInputs _ := [()]
  quantityArity := Empty.elim

/-- The three declarations are independent of additional Laws. -/
private def theory : Theory := ⟨signature, Empty, Empty.elim⟩

/-- The unary total operation reads its sole input, and both monos are empty. -/
private def model : Model theory where
  obj := show SHIGURE.Structure signature from
    { carrier _ := Bool
      total _ xs := xs.head
      relation _ := ∅
      partialDomain _ := ∅
      partialValue _ x := False.elim x.property
      quantity q := nomatch q }
  property n := nomatch n

private abbrev rule := NativeCartesian.rule theory
private abbrev unary : List signature.SortType := [()]
private abbrev UnaryInput := Intrinsic.Input rule model unary
private noncomputable abbrev structural := Intrinsic.ordered.{0,0,1,1,0,1,0,0} rule model
private noncomputable abbrev mode := Mode.ordered structural
private abbrev trueInput : UnaryInput := .cons true .empty
private abbrev totalTerm : Term signature unary () := Term.primitive (.total ())
private abbrev partialTerm : Term signature unary () := Term.primitive (.partialOp ())
private abbrev relationFormula : Formula signature unary := .atom (.rel () (fun i => i))
private abbrev full : MonoOver UnaryInput := MonoOver.mk (𝟙 UnaryInput)

/-- A constant value distinguishable from the named total operation at `true`. -/
private def falseMap : UnaryInput ⟶ Bool := ↾fun _ => false

/-- The true assignment precludes any map from the unary input into the empty subtype. -/
private theorem noEmptyLift (k : UnaryInput ⟶ ↥(∅ : Set UnaryInput)) : False :=
  (k trueInput).property

/-- The unary identity is the displayed total value. The constant false map is rejected. -/
theorem total_readout :
    Total mode totalTerm (rule.total model ()) ∧ ¬ Total mode totalTerm falseMap := by
  have actual : Total mode totalTerm (rule.total model ()) :=
    ⟨primitive rule model (.total ()), foldTerm_primitive mode _, Category.id_comp _⟩
  refine ⟨actual, fun wrong => ?_⟩
  exact Bool.false_ne_true (congrArg (fun f : UnaryInput ⟶ Bool => f trueInput) (wrong.unique actual))

/-- A readout of this primitive necessarily uses its displayed partial graph. -/
private theorem partial_graph_eq {g : StageValue UnaryInput Bool}
    (h : foldTerm mode partialTerm (View.actual rule model unary) = some g) :
    g = primitive rule model (.partialOp ()) :=
  Option.some.inj (h.symm.trans (foldTerm_primitive mode _))

/-- The nowhere-defined partial graph has no value at the identity input. -/
private theorem partial_has_no_identity :
    ¬ (primitive rule model (.partialOp ())).domain (𝟙 UnaryInput) := by
  intro h
  obtain ⟨_, lift, _, _⟩ := h
  exact noEmptyLift lift

/-- A total program exists for the unary identity. Its partial counterpart has no totality witness. -/
theorem total_programs :
    Nonempty (TotalProgram mode totalTerm) ∧ ¬ Nonempty (TotalProgram mode partialTerm) := by
  refine ⟨⟨TotalProgram.namedTotal mode ()⟩, ?_⟩
  rintro ⟨p⟩
  have h := p.defined
  rw [partial_graph_eq p.evaluated] at h
  exact partial_has_no_identity h

/-- The partial graph accepts its original empty mono and rejects the identity mono. -/
theorem guarded_readout :
    Guarded mode partialTerm (rule.domain model ()) (rule.partialValue model ()) ∧
      ¬ Guarded mode partialTerm full falseMap := by
  refine ⟨⟨primitive rule model (.partialOp ()), foldTerm_primitive mode _,
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩, (PartialProgram.namedPartial mode ()).backward⟩, ?_⟩
  rintro ⟨g, hg, hv, _⟩
  rw [partial_graph_eq hg] at hv
  exact partial_has_no_identity ⟨falseMap, hv⟩

/-- The partial-program type rejects a designated sieve containing the identity input. -/
theorem partial_programs :
    Nonempty (PartialProgram mode partialTerm (StageValue.monoSieve (rule.domain model ()))) ∧
      ¬ Nonempty (PartialProgram mode partialTerm (⊤ : Sieve UnaryInput)) := by
  refine ⟨⟨PartialProgram.namedPartial mode ()⟩, ?_⟩
  rintro ⟨p⟩
  have h := p.forward (𝟙 UnaryInput) (Sieve.top_apply _)
  rw [partial_graph_eq p.evaluated] at h
  exact partial_has_no_identity h

/-- The relation's displayed empty mono cannot be replaced with the full mono. -/
theorem predicate_readout :
    Predicate mode relationFormula (rule.relation model ()) ∧ ¬ Predicate mode relationFormula full := by
  have h := foldFormula_relation mode ()
  refine ⟨h, fun wrong => ?_⟩
  have eq := Option.some.inj (h.symm.trans wrong)
  have gener : StageValue.monoSieve full (𝟙 UnaryInput) := ⟨𝟙 _, Category.id_comp _⟩
  rw [← eq] at gener
  obtain ⟨lift, _⟩ := gener
  exact noEmptyLift lift

/-- An ordered circuit preserves the number of inputs because copying and dropping
have no licenses in this convention. -/
private theorem circuit_length {Γ Δ : List signature.SortType} (c : Circuit structural Γ Δ) :
    Γ.length = Δ.length := by
  induction c with
  | identity => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]
  | swap => rfl
  | drop _ _ cm unavailable =>
    change none = some cm at unavailable
    cases unavailable
  | copy _ _ cm unavailable _ _ _ =>
    change none = some cm at unavailable
    cases unavailable
  | comp _ _ hp hq => exact hp.trans hq

/-- Removing the binding position has no licensed route on the longer ordered input. -/
private theorem noTailRoute :
    routeWord structural (Γ := () :: unary) (Δ := unary) (fun i => .there i) = none := by
  classical
  unfold routeWord
  dsimp only
  split
  · rename_i eq
    have impossible : (1 : Nat) = 2 := congrArg (fun p => (Sigma.fst p).length) eq
    cases impossible
  · split
    · rename_i hasCircuit
      obtain ⟨c, _⟩ := hasCircuit
      have impossible : (2 : Nat) = 1 := circuit_length c
      cases impossible
    · rfl

/-- An existential binding whose outer context still has its original variable. -/
private def quantified : Formula signature unary := Formula.ex (s := ()) .truth

/-- The ordered mode cannot project away the binding position to interpret the existential. -/
private theorem quantified_unavailable : foldFormula mode quantified (View.actual rule model unary) = none := by
  have noTail : wire mode (View.actual rule model (() :: unary)) (fun i : Var unary _ => .there i) = none := by
    unfold wire wordRoute
    change ((routeWord structural (fun i : Var unary _ => .there i)).map _).bind _ = none
    rw [noTailRoute]
    rfl
  simp only [quantified, foldFormula, binderTail, noTail]

/-- The named relation has a predicate program. The unavailable existential has no such proof. -/
theorem predicate_programs :
    Nonempty (PredicateProgram mode relationFormula) ∧ ¬ Nonempty (PredicateProgram mode quantified) := by
  refine ⟨⟨PredicateProgram.namedRelation mode ()⟩, ?_⟩
  rintro ⟨p⟩
  have h := quantified_unavailable.symm.trans p.evaluated
  cases h

private abbrev variableOperands : Assignment (Term signature unary) unary := ⟨fun i => .var i⟩

/-- A literal binding as an operand goes outside the term constructors of the word compiler. -/
private def bindingOperands : Assignment (Term signature unary) unary :=
  .cons (.letBind (.var (.here : Var unary ())) (.var .here)) .empty

/-- The exact operand-forest type with its original terms fixed. -/
private abbrev OperandFiber (ts : Assignment (Term signature unary) unary) :=
  { f : OperandForest structural unary unary // (⟨@f.terms⟩ : Assignment (Term signature unary) unary) = ts }

/-- The variable family supplies a forest. A literal binding in its only position cannot supply one. -/
theorem operand_forests : Nonempty (OperandFiber variableOperands) ∧ ¬ Nonempty (OperandFiber bindingOperands) := by
  refine ⟨⟨⟨OperandForest.identity structural unary, rfl⟩⟩, ?_⟩
  rintro ⟨⟨forest, original⟩⟩
  obtain ⟨f, hf⟩ := forest.descends
  have noBinding : operandWord structural bindingOperands = none := rfl
  rw [original, noBinding] at hf
  cases hf

end SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic.ProgramPredicateExamples
