import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueDiagramRuns
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueExample
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRunExamples

/-! # Two observed loops in the fixed-value algorithm (Theorem 23.2)

## Implementation notes

Use the actual named choice of Theorem 22.2 at two independent loops.
Only the first loop belongs to the fixed shape. This permits an exchange
at the second vertex to satisfy every naturality and identification equation
between two valid completions. Testing comparisons only on the fixed shape
would accept this exchange. A constant loop tests the fixed-value condition
on an ordinary change, where no inverse is specified.
-/

namespace SHIGURE.FiniteDetermination.Search.FixedValueExample.Diagrams

open CategoryTheory Observation Labeling Presentation Reconstruction.ChoiceExample

/-- Each vertex of the ambient shape carries a loop, with the first loop fixed. -/
structure Position where
  /-- The second vertex is outside the prescribed diagram. -/
  second : Bool
  deriving DecidableEq

/-- There is one edge from a position to itself and no edge to the other position. -/
instance : Quiver Position where
  Hom a b := PLift (a = b)

/-- Parallel generators in this graph carry the same equality of endpoints. -/
private instance (a b : Position) : Subsingleton (a ⟶ b) :=
  ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩

/-- The generator of the chosen component of the ambient graph. -/
private def loop (b : Bool) : Generators.Edge Position := ⟨⟨b⟩,⟨b⟩,⟨rfl⟩⟩

/-- The two independent loops of the ambient graph, enumerated by endpoints. -/
private def graph : Generators Position where
  vertices := ⟨[⟨false⟩,⟨true⟩], by rintro ⟨b⟩; cases b <;> simp⟩
  vertexEq := inferInstance
  arrows a b :=
    if h : a = b then ⟨[⟨h⟩],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
    else ⟨[],fun f => (h f.down).elim⟩
  arrowEq _ _ _ _ := isTrue (Subsingleton.elim _ _)

/-- Both loops act over the identity interpretation of the expanded theory. -/
private def diagram : Diagram labels (Discrete Unit) Position where
  index _ := 𝟭 _
  word _ _ := Interpretation.identity augmented.theory
  square _ _ := rfl

/-- Arbitrary powers of each generator are available. -/
private def free : HomRel (Paths Position) := fun {_ _} _ _ => False

/-- The constant theory functor supplies the type index of Theorem 8.12. -/
private def types : diagram.FunctorTypes free where
  graph := graph
  equations := ⟨[],fun e => False.elim e.2.2.property⟩
  chart _ := ⟨(CategoryTheory.Functor.const _).obj augmented.theory,rfl⟩

/-- The original one-loop presentation of §23.1 selects just the first generator. -/
private def first : Shape Executions.free ⥤ Shape free :=
  lift Executions.free
    { obj := fun _ => vertex free ⟨false⟩
      map := fun _ => edge free (loop false).2.2 }
    (fun e => False.elim e.2.2.property)

/-- A loop may act identically or collapse to the chosen quantity.
Both maps respect all operation graphs and the total predicate. -/
private def action (b collapse : Bool) :
    input.Maps input (Interpretation.identity augmented.theory) (world b) (world b) :=
  ⟨fun _ x => if collapse then b else x,
    ((input.preservation input (Interpretation.identity augmented.theory)
      (world b) (world b)).correct _).mp (by cases b <;> cases collapse <;> rfl)⟩

/-- The fixed model chooses true and its generator has the prescribed action. -/
private def pins (collapse : Bool) : Diagram.FixedTypes types first where
  graph := Executions.graph
  route _ := Quiver.Path.nil.cons (loop false).2.2
  route_eq e := by
    unfold first
    rw [lift_edge]
    rfl
  values := {
    node := fun _ => point true
    word := fun _ => Interpretation.identity augmented.theory
    state := fun _ => action true collapse }
  lawful e := False.elim e.2.2.property
  pin _ _ := eqToHom (Subsingleton.elim _ _)
  natural _ := by
    refine ⟨assembleEdges _ _ (fun _ => Iso.refl augmented.theory) (fun _ => ?_),fun _ => rfl⟩
    exact (congrArg (fun f => f ≫ 𝟙 augmented.theory) (Category.id_comp (𝟙 augmented.theory))).trans
      (congrArg (fun f => 𝟙 augmented.theory ≫ f) (Category.id_comp (𝟙 augmented.theory))).symm

/-- Only the identity theory comparison is available at either position. -/
private def equality : TheoryEquality labels :=
  ⟨fun _ _ => true,fun _ _ _ _ => iff_of_true rfl rfl⟩

/-- Independently select the choice and the loop action at each vertex. -/
private def ambient (a b c e : Bool) : diagram.Solution free :=
  let w := fun v : Position => if v.second then b else a
  let k := fun v : Position => if v.second then e else c
  ⟨⟨⟨()⟩,fun v => world (w v),fun i => (action (w i.1) (k i.1)).val⟩,
    fun v => (point (w v)).value.property,
    by rintro ⟨v,u,⟨rfl⟩⟩; exact (action (w v) (k v)).property,
    fun i => False.elim i.2.2.property⟩

/-- The exchange and the identity both identify their underlying ambient
model with the prescribed model. Both squares commute on the first loop. -/
private def sample (a b c e : Bool) : ((pins c).fixed equality).Solution :=
  let raw : ((pins c).fixed equality).Raw :=
    ⟨ambient a b c e, fun _ => by
      cases a
      · exact exchange
      · exact 𝟙 (point true)⟩
  ⟨raw,(((pins c).fixed equality).scan.correct raw).mp (by cases a <;> cases c <;> rfl)⟩

/-- Theorem 23.2 on the same two loops. Vary the first vertex choice and its
identification while leaving the loop actions unchanged, or collapse the
second loop. The two prescribed diagrams stay fixed in both tests. -/
theorem diagram_test :
    fixed.DiagramValid (sample true true false false) ∧
    ¬ fixed.DiagramValid (sample false true false false) ∧
    ¬ fixed.DiagramValid (sample true true false true) :=
  ⟨(fixed.diagram_test_iff graph _).mp rfl,
    fun h => Bool.false_ne_true ((fixed.diagram_test_iff graph _).mpr h),
    fun h => Bool.false_ne_true ((fixed.diagram_test_iff graph _).mpr h)⟩

/-- The actual fixed diagram changes its action on false when collapsed.
The fixed-edge test itself rejects this arrow, although both fixed diagrams
are functors and the chosen identifications are identities. -/
theorem fixed_edge_test :
    let g : Generators.Edge Executions.V := ⟨Executions.root,Executions.root,()⟩
    fixed.test ⟨()⟩ ⟨()⟩ ((pins false).values.act g) = true ∧
    fixed.test ⟨()⟩ ⟨()⟩ ((pins true).values.act g) = false ∧
    ¬ fixed.DiagramValid (sample true true true false) :=
  ⟨rfl,rfl,fun h => Bool.false_ne_true ((fixed.test_iff _ _ _).mpr
    (h.2.1 ⟨Executions.root,Executions.root,()⟩))⟩

/-- On actual natural identifications, the same fixed model accepts the
identity and rejects the exchange of the two observation values. -/
theorem completion_test :
    let x := sample true true false false
    let y := sample false true false false
    fixed.FixesCompletion ((pins false).fixed equality) x.raw.ambient x.identification ∧
    ¬ fixed.FixesCompletion ((pins false).fixed equality) y.raw.ambient y.identification :=
  ⟨(fixed.diagram_valid_iff _).mp diagram_test.1,
    mt (fixed.diagram_valid_iff _).mpr diagram_test.2.1⟩

/-- Vary just the choice at the second vertex with both loops acting identically. -/
private def choice (b : Bool) := sample true b false false

/-- Identity at the first vertex and exchange at the second give a
genuine natural comparison before the fixed-sort test. -/
private def ambientExchange : (choice false).raw.ambient ⟶ (choice true).raw.ambient := by
  let f : (choice false).raw.ambient.Pair (choice true).raw.ambient :=
    ⟨𝟙 _, fun v => by
      rcases v with ⟨b⟩
      cases b
      · exact 𝟙 (point true)
      · exact exchange⟩
  have t : Diagram.Solution.typed f := by rintro ⟨b⟩; cases b <;> rfl
  refine ⟨f,t,fun i => (Diagram.Solution.states_iff f t i).mp ?_⟩
  rcases i with ⟨⟨b⟩,v,⟨rfl⟩⟩
  cases b <;> rfl

/-- The chosen identification on the first loop commutes, including
its theory component. Only the observation outside the fixed shape moves. -/
private def move : choice false ⟶ choice true :=
  ⟨ambientExchange,(((choice false).inspect (choice true) equality).correct _).mp rfl⟩

/-- Both records are valid, but both directions of the second component
fail the fixed-value test. Identity passes at the very same source. -/
theorem comparison_test :
    fixed.DiagramValid (choice false) ∧ fixed.DiagramValid (choice true) ∧
    fixed.DiagramPreserves (𝟙 (choice false)) ∧ ¬ fixed.DiagramPreserves move ∧
    ¬ fixed.DiagramPreserves (Groupoid.inv move) ∧
    fixed.test ⟨()⟩ ⟨()⟩ (Node.forward (move.val.val.2 ⟨true⟩)) = false ∧
    fixed.test ⟨()⟩ ⟨()⟩ (Node.backward (move.val.val.2 ⟨true⟩)) = false :=
  ⟨(fixed.diagram_test_iff graph _).mp rfl,diagram_test.1,fixed.diagram_preserves_id _,
    fun h => Bool.false_ne_true ((fixed.diagram_check_iff graph _).mpr h),
    fun h => Bool.false_ne_true ((fixed.diagram_check_iff graph _).mpr h),rfl,rfl⟩

/-- The same distinction holds on the actual isomorphisms in Definition 8.11. -/
theorem square_test :
    fixed.FixesSquare (Diagram.Fixed.Solution.homEquiv _ _ (𝟙 (choice false))) ∧
    ¬ fixed.FixesSquare (Diagram.Fixed.Solution.homEquiv _ _ move) :=
  ⟨(fixed.diagram_preserves_iff _).mp comparison_test.2.2.1,
    mt (fixed.diagram_preserves_iff _).mpr comparison_test.2.2.2.1⟩

/-- Fix the first loop with its identity action. The second loop still varies. -/
private abbrev Sample := ((pins false).fixed equality).Solution

/-- All other object conditions are unrestricted in the closure experiment. -/
private def objects : ObjectTests (Sample × Discrete Unit) :=
  ⟨Procedure.free _,Procedure.free _⟩

/-- Compare only from a source whose second loop sends false to the requested
value. In the fixed mode the admissible output is forced by the generator. -/
private def rule (want : Bool) (x y : Sample × Discrete Unit) :
    ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)) :=
  let read : Bool := x.1.raw.ambient.raw.state (loop true) () false
  ⟨⟨fun _ => read = want,fun _ => decide (read = want),fun _ => decide_eq_true_iff⟩,
    Procedure.free _,Procedure.free _⟩

/-- The loop acts identically at false on every fixed-value record. -/
private theorem rule_accepts {x y : Sample × Discrete Unit} (h : fixed.DiagramValid x.1)
    (f : (x.1 ⟶ y.1) × (x.2 ⟶ y.2)) : (rule false x y).valid f :=
  ⟨Option.some.inj (h.1 (loop true) ⟨(),false⟩ false rfl),True.intro,True.intro⟩

/-- The first rule needs closure only on fixed-value records. It rejects
the identity of an unrestricted record. The opposite rule fails even on
the fixed-value objects, so it cannot supply the required groupoid. -/
theorem laws_test :
    fixed.DiagramLaws objects (rule false) ∧
    ¬ fixed.DiagramLaws objects (rule true) ∧
    ∃ x, objects.valid x ∧ ¬ (rule false x x).valid (𝟙 _,𝟙 _) := by
  refine ⟨⟨fun _ h => rule_accepts h _,
    fun _ _ _ h _ _ _ _ _ _ _ _ => rule_accepts h _,
    fun _ _ _ h _ _ _ => rule_accepts h _⟩,?_,?_⟩
  · intro h
    have e := h.refl (x := (choice false,⟨()⟩)) ⟨True.intro,True.intro⟩ comparison_test.1
    exact Bool.false_ne_true e.1
  · exact ⟨(sample true true false true,⟨()⟩),⟨True.intro,True.intro⟩,
      fun h => Bool.false_ne_true h.1.symm⟩

/-- The only theory name and its sole comparison for the typed traversal. -/
private def catalogue : Catalogue (Discrete Unit) where
  types := ⟨[⟨()⟩],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  typeEq _ _ := isTrue (Subsingleton.elim _ _)
  comparisons x y :=
    ⟨[eqToHom (Subsingleton.elim x y)],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  equal _ _ _ _ := isTrue (Subsingleton.elim _ _)

/-- Independently retain the two named witnesses of the §23.1 execution example. -/
private abbrev Mark := Choice (fun _ : Unit => Bool)

/-- Enumerate all correspondences before the test on the selected name. -/
private def witnesses : Batch Mark :=
  Choice.batch single (fun _ => two) (fun _ => inferInstanceAs (DecidableEq Bool))

/-- Take the existing restriction on selected witnesses with constant evaluation. -/
private def filters (c : Bool) : Restrictions ((pins c).fixed equality).Solution Mark :=
  Executions.filters (fun _ => true) true

/-- Execute the restriction on the same primitive inventory for either fixed loop. -/
private def result (c : Bool) :=
  (pins c).run equality catalogue catalogue witnesses (fixed.withDiagramValues graph (filters c))

/-- With identity loops the successful record retains both witness names. -/
private def marked : (fixed.withDiagramValues graph (filters false)).Record :=
  ⟨(choice false,⟨()⟩),⟨comparison_test.1,rfl⟩,rfl⟩

/-- Both the observation and the independent witness test are effective.
The second-vertex exchange and the witness permutation fail different checks. -/
theorem comparison_failures :
    let H := fixed.withDiagramValues graph (filters false)
    (H.compare marked.data (choice true,⟨()⟩)).scan.failures (move,𝟙 marked.data.2) =
      [.comparison] ∧
    (H.compare marked.data marked.data).scan.failures (𝟙 marked.data.1,Executions.exchange) =
      [.witness] :=
  ⟨rfl,rfl⟩

/-- The accepted object, its identity and the composite row occur in the same
typed run with the two-element witness set. -/
theorem run_positive :
    (result false).solve.positive = true ∧
    marked ∈ (result false).output.objects.values ∧
    𝟙 marked ∈ ((result false).output.arrows marked marked).values ∧
    ⟨marked,marked,marked,𝟙 marked,𝟙 marked,𝟙 marked ≫ 𝟙 marked⟩ ∈
      (result false).output.compositions :=
  ⟨(result false).solve_iff.mpr ⟨marked⟩,(result false).output.objects.complete _,
    ((result false).output.arrows _ _).complete _,(result false).output.complete _ _⟩

/-- Every candidate with the collapsed fixed generator fails at its value false. -/
private theorem collapsed_empty :
    IsEmpty (fixed.withDiagramValues graph (filters true)).Record := by
  refine ⟨fun x => ?_⟩
  have h := ((fixed.diagram_objects_iff graph (filters true).objects x.data).mp x.valid).2
  exact Bool.false_ne_true ((fixed.test_iff _ _ _).mpr
    (h.2.1 ⟨Executions.root,Executions.root,()⟩))

/-- Theorem 23.2, negative case. The ordinary diagram exists. Requiring
the fixed sort to act identically rules out every completion, and replay
verifies the negative result on the full primitive search. -/
theorem run_negative :
    ((pins true).run equality catalogue catalogue witnesses (filters true)).solve.positive = true ∧
    (result true).solve.positive = false ∧
    (result true).replay (result true).certificate = true := by
  let a : (filters true).Record := ⟨(sample true true true false,⟨()⟩),rfl,rfl⟩
  exact ⟨((pins true).run equality catalogue catalogue witnesses (filters true)).solve_iff.mpr ⟨a⟩,
    Bool.eq_false_iff.mpr fun h => ((result true).solve_iff.mp h).elim collapsed_empty.false,
    (result true).check_certificate.mpr collapsed_empty⟩

end SHIGURE.FiniteDetermination.Search.FixedValueExample.Diagrams
