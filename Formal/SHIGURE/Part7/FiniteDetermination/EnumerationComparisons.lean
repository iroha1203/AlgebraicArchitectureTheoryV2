import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationLaws
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChanges

/-! # Finite preservation tests for changing-theory state maps (Theorem 23.2)

## Implementation notes

The translation is retained as a full Part 1 interpretation. The comparison
procedure executes the graph of its replacement word, even if the source
or target has partial operations. We split the three primitive tests of
Definition 8.1 to retain a separate failure code for each of them. Quantities
are included in the traversal of all operations. The semantic proof uses the
original Hom sets with their prescribed pullback target.
-/

universe u

namespace SHIGURE.FiniteDetermination.Search

open Observation ConstrainedChanges CategoryTheory Reconstruction

namespace Inventory

variable {S T : Theory.{u}} (d : Inventory S) (e : Inventory T) (i : Interpretation S T)

/-- One map for each original sort with target prescribed by the actual translation. -/
abbrev State := (s : S.signature.SortType) → d.frame.carrier s → e.frame.carrier (i.onSort s)

/-- Enumerate all assignments to every state-map table. -/
def states : Enumeration (d.State e i) :=
  letI := d.sortEq
  letI := d.data.carrierEq
  d.sorts.pi fun s => (d.data.carrier s).pi fun _ => e.data.carrier (i.onSort s)

/-- Named operations include measured quantities and nullary constants. -/
def operations : Enumeration (Operation S.signature) where
  values := d.data.total.values.map Operation.total ++
    d.data.partialOp.values.map Operation.partialOp ++ d.data.quantity.values.map Operation.quantity
  complete
    | .total f => List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (d.data.total.complete f)))
    | .partialOp p => List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (d.data.partialOp.complete p)))
    | .quantity q => List.mem_append_right _ (List.mem_map_of_mem (d.data.quantity.complete q))

variable (x : World d.frame) (y : World e.frame)

/-- The actual raw record of Definition 8.1, before any Law or preservation filters. -/
def record (f : d.State e i) : RawNativeChange i := ⟨x.model, y.model, f⟩

/-- At every source input and output pair execute the translated operation word. -/
def operationTest (f : d.State e i) : Bool :=
  d.operations.values.all fun o =>
    (d.data.tuples o.arity.inputs).values.all fun a =>
      (d.data.carrier o.arity.output).values.all fun z =>
        implies (d.graph x o a z)
          (e.term y (i.translation.operation o) ((d.record e i x y f).mapAssignment a) (f _ z))

/-- The operation test is exactly preservation of all translated graph instances. -/
theorem operationTest_iff (f : d.State e i) :
    d.operationTest e i x y f = true ↔
      ∀ (o : Operation S.signature) (a : Assignment d.frame.carrier o.arity.inputs)
        (z : d.frame.carrier o.arity.output), x.model.Graph o a z →
        (i.translation.operation o).Evaluates y.model ((d.record e i x y f).mapAssignment a)
          (f _ z) := by
  simp only [operationTest, all_iff, implies_iff, graph_iff, term_iff]

/-- Test the image of each true relation entry under its specified translation. -/
def relationTest (f : d.State e i) : Bool :=
  d.data.relation.values.all fun r =>
    (d.data.tuples (S.signature.relInputs r)).values.all fun a =>
      implies (x.relation r a)
        (e.formula y (i.translation.relation r) ((d.record e i x y f).mapAssignment a))

/-- No forward test imposes reflection of a relation. -/
theorem relationTest_iff (f : d.State e i) :
    d.relationTest e i x y f = true ↔
      ∀ (r : S.signature.Rel) (a : Assignment d.frame.carrier (S.signature.relInputs r)),
        a ∈ x.model.relation r →
        (i.translation.relation r).Holds y.model ((d.record e i x y f).mapAssignment a) := by
  simp only [relationTest, all_iff, implies_iff, formula_iff]
  rfl

/-- Check definedness of every translated partial primitive on its original domain. -/
def domainTest (f : d.State e i) : Bool :=
  d.data.partialOp.values.all fun p =>
    (d.data.tuples (S.signature.partialArity p).inputs).values.all fun a =>
      implies (x.partialOp p a).isSome
        (e.formula y (i.translation.partialDomain p) ((d.record e i x y f).mapAssignment a))

/-- The domain test agrees with the domain clause of Definition 8.1. -/
theorem domainTest_iff (f : d.State e i) :
    d.domainTest e i x y f = true ↔
      ∀ (p : S.signature.Partial) (a : Assignment d.frame.carrier (S.signature.partialArity p).inputs),
        a ∈ x.model.partialDomain p →
        (i.translation.partialDomain p).Holds y.model ((d.record e i x y f).mapAssignment a) := by
  simp only [domainTest, all_iff, implies_iff, formula_iff]
  rfl

/-- All preservation constraints, with independent diagnostics for the three clauses. -/
def preservation : Scan (fun f => (d.record e i x y f).rawPrimitivePreserves) :=
  let ops := Scan.test .operation (d.operationTest e i x y) (d.operationTest_iff e i x y)
  let rel := Scan.test .relation (d.relationTest e i x y) (d.relationTest_iff e i x y)
  let dom := Scan.test .domain (d.domainTest e i x y) (d.domainTest_iff e i x y)
  (ops.both (rel.both dom)).iff fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.operation, h.relation, h.partialDomain⟩⟩

/-- Exact output on the specified endpoints before any additional conditions. -/
abbrev Maps := {f : d.State e i // (d.record e i x y f).rawPrimitivePreserves}

/-- All state maps are found using primitive evaluation at finite tuples. -/
def maps : Enumeration (d.Maps e i x y) :=
  (d.preservation e i x y).solutions (d.states e i)

/-- The finite test is equivalent to existence of the actual arrow with exactly
these components. The check itself uses no search over semantic arrows. -/
theorem preservation_iff_hom (hx : S.Holds x.model) (hy : T.Holds y.model)
    (f : d.State e i) :
    (d.preservation e i x y).failures f = [] ↔
      ∃ h : (⟨x.model, hx⟩ : Model S) ⟶ i.pullback.obj ⟨y.model, hy⟩,
        ∀ s a, h.hom.onSort s a = f s a :=
  ((d.preservation e i x y).correct f).trans ((d.record e i x y f).native_hom_iff hx hy)

variable (a : d.Lawful) (b : e.Lawful)

/-- The full set of successful maps agrees with the Hom into the translated model. -/
noncomputable def homEquiv :
    d.Maps e i a.val b.val ≃ (d.native a ⟶ i.pullback.obj (e.native b)) where
  toFun f := (d.record e i a.val b.val f.val).actualModelHom a.property b.property f.property
  invFun h := ⟨h.hom.onSort, (d.record e i a.val b.val h.hom.onSort).preserves_of_hom
    a.property b.property h (fun _ _ => rfl)⟩
  left_inv _ := rfl
  right_inv _ := Model.hom_ext fun _ _ => rfl

/-- Theorem 22.2 receives every accepted state map, with all original endpoints fixed. -/
noncomputable def localHomEquiv :
    d.Maps e i a.val b.val ≃
      (LocalModel.read (d.native a) ⟶ LocalModel.read (i.pullback.obj (e.native b))) :=
  (d.homEquiv e i a b).trans (LocalModel.homEquiv _ _)

/-- The final object of the total category retains the original theory and model. -/
noncomputable def endpoint : TotalModel.{u} := TotalModel.ofModel S (d.native a)

/-- All actual total arrows lying over the specified theory interpretation. -/
noncomputable abbrev Over := {f : d.endpoint a ⟶ e.endpoint b // f.base = Theory.ofInterpretation i}

/-- The state Hom is the entire fiber over the recorded theory arrow. -/
noncomputable def overEquiv :
    (d.native a ⟶ i.pullback.obj (e.native b)) ≃ d.Over e i a b where
  toFun f := ⟨TotalModel.homMk (Theory.ofInterpretation i) f, rfl⟩
  invFun := by
    rintro ⟨⟨q, f⟩, h⟩
    change q = Theory.ofInterpretation i at h
    subst q
    exact f
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨q, f⟩, h⟩
    change q = Theory.ofInterpretation i at h
    subst q
    rfl

/-- Theorem 23.2, complete correspondence of all surviving state tables with
the native theory-changing arrows over this translation. -/
noncomputable def totalHomEquiv :
    d.Maps e i a.val b.val ≃ d.Over e i a b :=
  (d.homEquiv e i a b).trans (d.overEquiv e i a b)

/-- The semantic change keeps the exact state map on every state. -/
theorem totalHomEquiv_apply (f : d.Maps e i a.val b.val) (s : S.signature.SortType)
    (z : d.frame.carrier s) :
    (TotalModel.state (d.totalHomEquiv e i a b f).val).hom.onSort s z = f.val s z := rfl

end Inventory

end SHIGURE.FiniteDetermination.Search
