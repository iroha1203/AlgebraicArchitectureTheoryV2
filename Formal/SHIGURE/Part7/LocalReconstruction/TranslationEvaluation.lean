import Formal.SHIGURE.Part1.TotalModels
import Formal.SHIGURE.Part7.LocalReconstruction.GraphExamples
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Pullback by evaluating the translated syntax on primitive tables (§22.2)

## Implementation notes

A change of theory replaces a generator by a term and a membership test
by a formula. Restricting to a list of names would lose this possibility.
We form the new table first, using the local evaluators for those terms
and formulas. When a slot must contain a value, the derivation in the
interpretation provides totality. Comparison with the native pullback
proves that all tests hold and identifies its assembly.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Translated

open CategoryTheory

variable {S T : Theory.{u}} (i : Interpretation S T) (b : LocalModel T)

/-- Retype each tuple along the actual sort map, then evaluate the replacement term. -/
def output (o : Operation S.signature)
    (x : Assignment (b.carrier ∘ i.onSort) o.arity.inputs) (y : b.carrier (i.onSort o.arity.output)) :
    Prop :=
  Primitive.evaluates b.tables (i.translation.operation o) (x.mapSorts i.onSort) y

/-- A positive and a negative test on the identity interpretation of the two-state example. -/
theorem identity_test :
    let t := Interpretation.identity GraphExamples.theory
    let a := LocalModel.read (GraphExamples.model false)
    let x := Assignment.cons (X := a.carrier) (s := ()) true Assignment.empty
    output t a (.total ()) x true ∧ ¬ output t a (.total ()) x false := by
  dsimp only
  unfold output
  change Primitive.evaluates (Primitive.read (GraphExamples.data false)) _ _ _ ∧
    ¬ Primitive.evaluates (Primitive.read (GraphExamples.data false)) _ _ _
  rw [Primitive.evaluates_read, Primitive.evaluates_read]
  constructor
  · refine ⟨Assignment.cons true Assignment.empty, ?_,
      ((GraphExamples.data false).graph_total_iff _ _ _).mpr rfl⟩
    intro t j
    cases j with
    | here => rfl
    | there i => cases i
  · rintro ⟨x, hx, h⟩
    exact Ne.symm Bool.false_ne_true ((show true = x.head from hx .here).trans
      (((GraphExamples.data false).graph_total_iff _ _ _).mp h))

/-- The evaluated graph agrees with the translated native model, including partial operations. -/
theorem output_iff (o : Operation S.signature) (x y) :
    output i b o x y ↔ (i.pullbackModel b.assemble).obj.Graph o x y :=
  (Primitive.evaluates_assemble b.tables b.valid _ _ _).trans
    (i.pullback_graph_iff b.assemble.obj b.assemble.property o x y).symm

/-- A declared total symbol has a unique output on every tuple of the reindexed carriers. -/
theorem total_output (f : S.signature.Total) (x) :
    ∃! y, output i b (.total f) x y := by
  simp only [output_iff, Structure.graph_total_iff]
  exact existsUnique_eq'

/-- A translated quantity also has a single value. -/
theorem quantity_output (q : S.signature.Quantity) (x) :
    ∃! y, output i b (.quantity q) x y := by
  simp only [output_iff, Structure.graph_quantity_iff]
  exact existsUnique_eq'

/-- Supply the value of every translated item by local evaluation. -/
def tables : Primitive (σ := S.signature) (b.carrier ∘ i.onSort) :=
  Tables.read fun s => match s with
  | .total f x y => ULift.up (output i b (.total f) x y)
  | .constant f _ x => Classical.choose (total_output i b f x)
  | .relation r x =>
    ULift.up (Primitive.holds b.tables (i.translation.relation r) (x.mapSorts i.onSort))
  | .domain p x =>
    ULift.up (Primitive.holds b.tables (i.translation.partialDomain p) (x.mapSorts i.onSort))
  | .partialOp p x y => ULift.up (output i b (.partialOp p) x y)
  | .quantity q x => Classical.choose (quantity_output i b q x)

/-- Agreement of every finite table follows by checking the six kinds of singleton. -/
theorem tables_eq :
    tables i b = Primitive.read (i.pullbackModel b.assemble).obj := by
  apply Tables.ext
  intro s
  cases s with
  | total f x y => exact congrArg ULift.up (propext (output_iff i b (.total f) x y))
  | partialOp p x y => exact congrArg ULift.up (propext (output_iff i b (.partialOp p) x y))
  | constant f _ x =>
    have h := (Classical.choose_spec (total_output i b f x)).1
    exact (((i.pullbackModel b.assemble).obj.graph_total_iff f x _).mp ((output_iff i b (.total f) x _).mp h)).symm
  | quantity q x =>
    have h := (Classical.choose_spec (quantity_output i b q x)).1
    exact (((i.pullbackModel b.assemble).obj.graph_quantity_iff q x _).mp ((output_iff i b (.quantity q) x _).mp h)).symm
  | relation r x =>
    exact congrArg ULift.up (propext (Primitive.holds_assemble b.tables b.valid
      (i.translation.relation r) (x.mapSorts i.onSort)))
  | domain p x =>
    exact congrArg ULift.up (propext (Primitive.holds_assemble b.tables b.valid
      (i.translation.partialDomain p) (x.mapSorts i.onSort)))

/-- The validity tests and Laws on this new local object are consequences. -/
def pull : LocalModel S where
  carrier := b.carrier ∘ i.onSort
  tables := tables i b
  valid := by rw [tables_eq]; exact Primitive.valid_read _
  laws := by rw [tables_eq]; exact (LocalModel.read (i.pullbackModel b.assemble)).laws

/-- Reading after native pullback computes the independently translated object. -/
theorem pull_eq : pull i b = LocalModel.read (i.pullbackModel b.assemble) :=
  LocalModel.ext_tables rfl (heq_of_eq (tables_eq i b))

/-- The assembly comparison of §22.2 is an equality for the actual chosen pullbacks. -/
theorem assemble_pull : (pull i b).assemble = i.pullback.obj b.assemble := by
  rw [pull_eq, LocalModel.assemble_read]
  rfl

end SHIGURE.Reconstruction.Translated
