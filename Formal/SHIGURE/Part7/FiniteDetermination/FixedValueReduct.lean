import Formal.SHIGURE.Part1.ContextSelectedRoundtrip
import Formal.SHIGURE.Part1.NameOnlyComposition
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueExample
import Formal.SHIGURE.Part7.LocalReconstruction.LocalExamples

/-! # Testing prescribed primitive structures in Theorem 23.2

## Implementation notes

Definition 2.2 and Construction 22.1 prescribe every entry of a named reduct.
Use the actual carriers of the ambient inventory at those names, as in
Construction 7.5. Enumerate the fixed symbols and use the finite Boolean and
optional tables of Chapter 18 for their interpretations. There are no free
slots in the prescribed structure. Candidate slots still vary independently.

Compare each relation, domain and operation graph at every tuple in both
truth values. This also covers quantities, empty output sorts and nullary
operations. Equality up to an isomorphism could change a named value.
The primitive tests instead give literal structure equality via
`Structure.eq_of_graphs`. Only the proof of semantic exhaustiveness needs
to encode arbitrary predicates back into finite tables.
-/

universe u

namespace SHIGURE.FiniteDetermination.Search

open Observation Reconstruction

variable {T : Theory.{u}} {S : Signature.{u}}

/-- Use the specified carriers of Theorem 23.2 at all the fixed sorts of
Construction 7.5. The fixed structure itself contains no independent choices. -/
@[simps] def Inventory.fixedFrame (d : Inventory T) (n : Subsignature S T.signature) : Frame S :=
  ⟨d.frame.carrier ∘ n.val.onSort, Set.univ, PEmpty, PEmpty.elim⟩

/-- The finite input for a prescribed structure in Definition 2.2. The
inclusion determines lookup equality and all carrier enumerations. -/
@[ext] structure FixedReduct (d : Inventory T) (n : Subsignature S T.signature) where
  /-- All prescribed sort names. -/
  sorts : Enumeration S.SortType
  /-- The fixed total symbols. -/
  total : Enumeration S.Total
  /-- The fixed relation symbols. -/
  relation : Enumeration S.Rel
  /-- The fixed partial symbols, including their domain declarations. -/
  partialOp : Enumeration S.Partial
  /-- The fixed quantities, including any named constants. -/
  quantity : Enumeration S.Quantity
  /-- Values, relation bits and optional outputs supplied for those symbols. -/
  table : World (d.fixedFrame n)

namespace FixedReduct

variable {d : Inventory T} {n : Subsignature S T.signature} (r : FixedReduct d n)

/-- Apply the existing graph evaluator on the prescribed signature.
All Laws are checked separately on the ambient candidate. -/
@[simps] def input : Inventory S.emptyTheory where
  frame := d.fixedFrame n
  data := {
    carrier := fun s => d.data.carrier (n.val.onSort s)
    carrierEq := fun s => d.data.carrierEq (n.val.onSort s)
    total := r.total
    totalEq := by letI := d.data.totalEq; exact n.property.2.1.decidableEq
    relation := r.relation
    relationEq := by letI := d.data.relationEq; exact n.property.2.2.1.decidableEq
    partialOp := r.partialOp
    partialOpEq := by letI := d.data.partialOpEq; exact n.property.2.2.2.1.decidableEq
    quantity := r.quantity
    quantityEq := by letI := d.data.quantityEq; exact n.property.2.2.2.2.decidableEq
    slot := ⟨[], fun x => nomatch x⟩
    slotEq := fun x => nomatch x
    value := fun x => nomatch x }
  sorts := r.sorts
  sortEq := by letI := d.sortEq; exact n.property.1.decidableEq
  laws := ⟨[], fun x => nomatch x⟩

/-- The prescribed structure of Definition 2.2, decoded from the fixed tables. -/
def model : Structure S := r.table.model

/-- The fixed carriers are literally the declared carriers at the included names. -/
theorem model_carrier : r.model.carrier = d.frame.carrier ∘ n.val.onSort := rfl

variable (w : World d.frame)

/-- Compare relation bits on every fixed tuple, including negative entries. -/
def relationTest : Bool :=
  r.relation.values.all fun i =>
    (r.input.data.tuples (S.relInputs i)).values.all fun x =>
      decide (w.relation (n.val.onRel i) (n.val.relInputs i ▸ x.mapSorts n.val.onSort) =
        r.table.relation i x)

/-- The relation test checks membership and reflection in the actual reduct. -/
theorem relation_test_iff : r.relationTest w = true ↔
    ∀ i (x : Assignment r.model.carrier (S.relInputs i)),
      x ∈ (n.val.restrict w.model).relation i ↔ x ∈ r.model.relation i := by
  rw [relationTest, all_iff]
  refine forall_congr' fun i => ?_
  rw [all_iff]
  exact forall_congr' fun _ => decide_eq_true_iff.trans Bool.eq_iff_iff

/-- Check the presence bit of each fixed partial operation at every input. -/
def domainTest : Bool :=
  r.partialOp.values.all fun i =>
    (r.input.data.tuples (S.partialArity i).inputs).values.all fun x =>
      decide ((w.partialOp (n.val.onPartial i)
        (congrArg Arity.inputs (n.val.partialArity i) ▸ x.mapSorts n.val.onSort)).isSome =
          (r.table.partialOp i x).isSome)

/-- Undefined inputs are retained exactly, even for empty output carriers. -/
theorem domain_test_iff : r.domainTest w = true ↔
    ∀ i (x : Assignment r.model.carrier (S.partialArity i).inputs),
      x ∈ (n.val.restrict w.model).partialDomain i ↔ x ∈ r.model.partialDomain i := by
  rw [domainTest, all_iff]
  refine forall_congr' fun i => ?_
  rw [all_iff]
  exact forall_congr' fun _ => decide_eq_true_iff.trans Bool.eq_iff_iff

/-- Test the three families of fixed graphs on the full input-output products. -/
def graphTest : Bool :=
  r.input.operations.values.all fun o =>
    (r.input.data.tuples o.arity.inputs).values.all fun x =>
      (r.input.data.carrier o.arity.output).values.all fun y =>
        decide (d.graph w (n.val.operation o)
          (congrArg Arity.inputs (n.val.operationArity o) ▸ x.mapSorts n.val.onSort)
          (cast (congrArg d.frame.carrier (congrArg Arity.output (n.val.operationArity o))) y) =
            r.input.graph r.table o x y)

/-- The arity transports in every tested graph coincide with those in the
restriction of the semantic structure along the subsignature. -/
theorem graph_test_iff : r.graphTest w = true ↔
    ∀ (o : Operation S) (x : Assignment r.model.carrier o.arity.inputs)
      (y : r.model.carrier o.arity.output),
      (n.val.restrict w.model).Graph o x y ↔ r.model.Graph o x y := by
  simp only [graphTest, all_iff, decide_eq_true_iff]
  refine forall_congr' fun o => forall_congr' fun x => forall_congr' fun y => ?_
  rw [Bool.eq_iff_iff, d.graph_iff, r.input.graph_iff, n.val.restrict_graph_iff]
  rfl

/-- Test every component of the prescribed structure on a raw table. -/
def test : Bool := r.relationTest w && (r.domainTest w && r.graphTest w)

/-- Componentwise comparison characterizes equality once the carriers
have been identified. This also gives necessity with all transports. -/
private theorem entries_iff (A B : Structure S) (h : A.carrier = B.carrier) :
    ((∀ i (x : Assignment B.carrier (S.relInputs i)),
      x.map (fun s => cast (congrFun h.symm s)) ∈ A.relation i ↔ x ∈ B.relation i) ∧
    (∀ i (x : Assignment B.carrier (S.partialArity i).inputs),
      x.map (fun s => cast (congrFun h.symm s)) ∈ A.partialDomain i ↔ x ∈ B.partialDomain i) ∧
    (∀ (o : Operation S) (x : Assignment B.carrier o.arity.inputs) (y : B.carrier o.arity.output),
      A.Graph o (x.map (fun s => cast (congrFun h.symm s))) (cast (congrFun h.symm _) y) ↔
        B.Graph o x y)) ↔ A = B := by
  refine ⟨fun c => Structure.eq_of_graphs h c.1 c.2.1 c.2.2, ?_⟩
  rintro rfl
  exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- The fixed-object test in Theorem 23.2 is precisely the equality required
by `FixedModel`, including the values on the full partial domains. -/
theorem test_iff : r.test w = true ↔ n.val.restrict w.model = r.model := by
  rw [test, Bool.and_eq_true, Bool.and_eq_true, relation_test_iff, domain_test_iff, graph_test_iff]
  exact entries_iff (n.val.restrict w.model) r.model rfl

/-- On each lawful table the same computation checks all designated
entries of the local reading in Construction 22.1. -/
theorem local_test_iff (a : d.Lawful) :
    r.test a.val = true ↔ (LocalModel.read (d.native a)).reduct n.val = Raw.read r.model := by
  rw [LocalModel.reduct_eq_iff, LocalModel.assemble_read]
  exact r.test_iff _

/-- Every mathematical structure on the prescribed carriers can be used as
the fixed data. Only this representation proof encodes arbitrary relations. -/
theorem represent (d : Inventory T) (n : Subsignature S T.signature)
    (sorts : Enumeration S.SortType) (totals : Enumeration S.Total) (relations : Enumeration S.Rel)
    (partials : Enumeration S.Partial) (quantities : Enumeration S.Quantity)
    (M : Structure S) (h : M.carrier = d.frame.carrier ∘ n.val.onSort) :
    ∃ r : FixedReduct d n, r.model = M ∧
      ∀ w : World d.frame, r.test w = true ↔ n.val.restrict w.model = M := by
  let table : World (d.fixedFrame n) := World.ofModel M h (fun i => nomatch i)
  let r : FixedReduct d n := ⟨sorts, totals, relations, partials, quantities, table⟩
  have e : r.model = M := World.model_ofModel (F := d.fixedFrame n) M h _
  exact ⟨r, e, fun w => (r.test_iff w).trans (by rw [e])⟩

/-- Terminating primitive condition for the object filters of Theorem 23.2. -/
def procedure : Procedure (World d.frame) :=
  ⟨fun a => n.val.restrict a.model = r.model, r.test, r.test_iff⟩

/-- The procedure can be run on raw candidates before imposing any Laws. -/
theorem procedure_iff : r.procedure.condition w ↔ n.val.restrict w.model = r.model :=
  Iff.rfl

/-- Keep failures of the ambient Laws and the prescribed entries separately. -/
def scan : Scan (fun a : World d.frame => T.Holds a.model ∧ n.val.restrict a.model = r.model) :=
  (d.lawScan .law).both (r.procedure.scan .fixedState)

/-- The accepted primitive tables of Definition 2.2 with their independent slot data. -/
abbrev Accepted :=
  {a : World d.frame // T.Holds a.model ∧ n.val.restrict a.model = r.model}

/-- The entire finite list of successful candidates, with evidence of both checks. -/
def enumerate : Enumeration r.Accepted := r.scan.solutions d.candidates

/-- A raw table occurs in the output precisely when it is lawful and its
entire named reduct equals the prescribed structure. -/
theorem mem_enumerate_iff : (∃ a ∈ r.enumerate.values, a.val = w) ↔
    T.Holds w.model ∧ n.val.restrict w.model = r.model := by
  constructor
  · rintro ⟨a, _, rfl⟩
    exact a.property
  · exact fun h => ⟨⟨w, h⟩, r.enumerate.complete _, rfl⟩

/-- Forget the fixed entries condition when using the ambient comparison algorithms. -/
@[simps] def lawful (a : r.Accepted) : d.Lawful := ⟨a.val, a.property.1⟩

/-- The resulting ambient model has precisely the prescribed reduct. -/
theorem fixed (a : r.Accepted) : n.val.restrict (d.native (r.lawful a)).obj = r.model :=
  a.property.2

/-- Every accepted table gives an actual object of the fixed-data category. -/
def native (a : r.Accepted) : FixedModel T n r.model :=
  ⟨d.native (r.lawful a), r.fixed a⟩

/-- Forgetting the fixed data agrees with the ambient model conversion. -/
theorem native_model (a : r.Accepted) : (r.native a).model = d.native (r.lawful a) := rfl

/-- In Definition 2.2 an equality of underlying structures fixes the entire object. -/
private theorem native_ext {M : Structure S} {A B : FixedModel T n M}
    (e : A.model.obj = B.model.obj) : A = B := by
  have h : A.model = B.model := CategoryTheory.ObjectProperty.FullSubcategory.ext e
  cases A
  cases B
  cases h
  rfl

/-- Theorems 22.2 and 23.2 on objects. Every fixed model on the named carriers
occurs with each possible assignment and reassembles to that very model. -/
theorem native_complete (A : FixedModel T n r.model) (h : A.model.obj.carrier = d.frame.carrier)
    (z : ∀ i, d.frame.Value i) :
    ∃ a ∈ r.enumerate.values, r.native a = A ∧ a.val.slot = z ∧
      (Fixed.read (r.native a)).assemble = A := by
  obtain ⟨v, _, hv, hz⟩ := d.exhaustive A.model.obj h z
  let a : r.Accepted := ⟨v, by rw [hv]; exact ⟨A.model.property, A.fixed⟩⟩
  have e : r.native a = A := native_ext hv
  exact ⟨a, r.enumerate.complete a, e, hz, (Fixed.assemble_read _).trans e⟩

/-- Semantic objects in the input range, with the actual named slot assignments. -/
abbrev Native := {A : FixedModel T n r.model // A.model.obj.carrier = d.frame.carrier} ×
  ((i : d.frame.Slot) → d.frame.Value i)

/-- Retain the slot values when interpreting a successful candidate. -/
@[simps] def output (a : r.Accepted) : r.Native := (⟨r.native a, rfl⟩, a.val.slot)

/-- No two distinct accepted tables describe the same fixed model and choices. -/
theorem output_bijective : Function.Bijective r.output := by
  constructor
  · intro a b e
    exact Subtype.ext (World.ext (congrArg (fun y => y.1.val.model.obj) e)
      (congrArg Prod.snd e))
  · rintro ⟨⟨A,h⟩,z⟩
    obtain ⟨a, _, e, hz, _⟩ := r.native_complete A h z
    exact ⟨a, Prod.ext (Subtype.ext e) hz⟩

/-- Traverse actual fixed models without requiring equality on semantic objects. -/
@[simps] def objects : Enumeration r.Native where
  values := r.enumerate.values.map r.output
  complete y := by
    obtain ⟨a, ha⟩ := r.output_bijective.2 y
    exact List.mem_map.mpr ⟨a, r.enumerate.complete _, ha⟩

/-- Each raw candidate has a row recording both failures independently.
The order is fixed so repeated candidates pose no ambiguity at replay. -/
theorem report_iff (reasons : List Check) :
    (w, reasons) ∈ r.scan.report d.candidates ↔
      (if d.lawful w then [] else [.law]) ++
        (if r.test w then [] else [.fixedState]) = reasons :=
  r.scan.mem_report d.candidates w reasons

/-- A complete failure log verifies the absence of actual fixed models with
slot assignments on these carriers. Replay checks every supplied entry. -/
theorem replay_iff (rows : List (List Check)) :
    r.scan.replay d.candidates rows = true ↔
      rows = r.scan.log d.candidates ∧ IsEmpty r.Native := by
  rw [Scan.replay_iff]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun y => ?_⟩, ?_⟩
  · obtain ⟨a, _⟩ := r.output_bijective.2 y
    exact h ⟨a.val, a.property⟩
  · rintro h ⟨a, ha⟩
    exact h.false (r.output ⟨a, ha⟩)

end FixedReduct

namespace FixedValueExample

open ChoiceExample

/-- Prescribe just the value sort of the two-point model of Theorem 22.2.
Every observation and the chosen witness remain in the expansion. -/
def carrierOnly : FixedReduct input inclusion :=
  let empty : Enumeration Empty := ⟨[], fun i => nomatch i⟩
  ⟨single, empty, empty, empty, empty,
    ⟨(fun i => nomatch i), (fun i => nomatch i), (fun i => nomatch i),
      (fun i => nomatch i), (fun i => nomatch i)⟩⟩

/-- Fixing only the bare subsignature retains both real choices of Theorem 22.2. -/
theorem both_choices (b : Bool) :
    carrierOnly.model = values ∧
      ∃ a ∈ carrierOnly.enumerate.values, (carrierOnly.native a).model = (candidate b).model := by
  have he := (carrierOnly.test_iff (world b)).mp rfl
  let a : carrierOnly.Accepted := ⟨world b, (point b).value.property, he⟩
  have eq := (congrArg inclusion.val.restrict (world_model b)).trans (candidate b).fixed
  exact ⟨he.symm.trans eq, a, carrierOnly.enumerate.complete a,
    CategoryTheory.ObjectProperty.FullSubcategory.ext (world_model b)⟩

/-- Now prescribe every symbol, including the named value zero. An empty
relation tests consistency with the separate existential Law. -/
def prescribed (full : Bool) : FixedReduct input GraphExamples.names :=
  ⟨single, single, single, single, single,
    ⟨(world false).total, fun _ _ => full, (world false).partialOp,
      (world false).quantity, fun i => nomatch i⟩⟩

/-- The same two lawful models now give opposite answers to the actual
procedure. The report distinguishes the fixed-value failure from a Law failure. -/
theorem chosen_reduct :
    (prescribed true).procedure.condition (world false) ∧
    ¬ (prescribed true).procedure.condition (world true) ∧
    (world false, []) ∈ (prescribed true).scan.report input.candidates ∧
    (world true, [.fixedState]) ∈ (prescribed true).scan.report input.candidates :=
  ⟨((prescribed true).procedure.correct _).mp rfl,
    fun h => Bool.false_ne_true (((prescribed true).procedure.correct _).mpr h),
    ((prescribed true).report_iff _ _).mpr rfl, ((prescribed true).report_iff _ _).mpr rfl⟩

/-- Alter just one primitive family at a time. In particular, changing a
partial value on its unchanged domain is detected by the graph test. -/
theorem primitive_failures :
    (prescribed true).relationTest {world false with relation := fun _ x => x.head} = false ∧
    (prescribed true).domainTest {world false with partialOp := fun _ _ => none} = false ∧
    (prescribed true).graphTest {world false with total := fun _ x => !x.head} = false ∧
    (prescribed true).graphTest
      {world false with partialOp := fun _ x => some (!x.head)} = false ∧
    (prescribed true).graphTest (world true) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The empty relation contradicts the original existential Law, even before
any slot or carrier condition is imposed on the fixed models. -/
theorem no_empty_relation :
    IsEmpty (FixedModel augmented.theory GraphExamples.names (prescribed false).model) := by
  refine ⟨fun A => ?_⟩
  have h := A.model.property
  have e := (SignatureNames.restrict_identity A.model.obj).symm.trans A.fixed
  rw [e] at h
  exact Bool.false_ne_true
    ((input.lawful_iff {world false with relation := fun _ _ => false}).mpr h)

/-- The exhaustive failure log verifies for the inconsistent prescription.
No log can certify absence for the original two-point model. -/
theorem reduct_replay :
    (prescribed false).scan.replay input.candidates
      ((prescribed false).scan.log input.candidates) = true ∧
    ∀ rows, ¬ (prescribed true).scan.replay input.candidates rows = true := by
  refine ⟨((prescribed false).replay_iff _).mpr
    ⟨rfl, ⟨fun y => no_empty_relation.false y.1.val⟩⟩, ?_⟩
  intro rows h
  exact (((prescribed true).replay_iff _).mp h).2.false
    ((prescribed true).output ⟨world false, (point false).value.property, chosen_reduct.1⟩)

end FixedValueExample

end SHIGURE.FiniteDetermination.Search
