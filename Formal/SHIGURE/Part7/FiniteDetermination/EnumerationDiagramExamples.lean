import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationPredicateExamples

/-! # Independent checks on the loop, its presentation and its fixed part (§23.1)

Changing the interpretation of the relation, the action of the loop,
the declared type correspondence or the chosen identification can cause
different tests to fail on the same finite input shape.

## Implementation notes

The loop gives infinitely many paths from one generator in Theorem 23.2. Testing only
the ambient free diagram would miss the path relation and the fixed naturality
equation. Both are therefore tested separately on the same generator action.
-/

namespace SHIGURE.FiniteDetermination.Search.DiagramExamples

open CategoryTheory Labeling Presentation Executions Examples

/-- The unique named loop used throughout the comparison tests. -/
def generator : Generators.Edge V := ⟨root,root,()⟩

/-- The generator enumeration contains precisely this loop. -/
theorem only_generator (e : Generators.Edge V) : e = generator :=
  List.mem_singleton.mp (graph.edges.complete e)

namespace Required

/-- The unary relation must hold at every element of the designated sort. -/
def theory : Theory.{0} :=
  ⟨OnePoint.sig, Unit, fun _ => ⟨[()], .truth, .atom (.rel () (fun i => i))⟩⟩

/-- Use the singleton carrier and enumerate the one quantified Law. -/
def inventory : Inventory theory where
  frame := (OnePoint.input single).frame
  data := (OnePoint.input single).data
  sorts := single
  sortEq := inferInstanceAs (DecidableEq Unit)
  laws := single

/-- No variation of theory label is needed to check the relation test. -/
def labels : Labeling.{0} (Discrete Unit) where
  theory _ := theory
  input _ := inventory
  word _ := Interpretation.identity theory
  word_id _ := rfl
  word_comp _ _ := (Category.id_comp (𝟙 theory)).symm

/-- Both ends of the loop have the same required predicate. -/
def diagram : Diagram labels (Discrete Unit) V where
  index _ := 𝟭 _
  word _ _ := Interpretation.identity theory
  square _ _ := rfl

/-- Change only the predicate bit in a raw singleton diagram. -/
def candidate (b : Bool) : diagram.Raw :=
  ⟨⟨()⟩, fun _ => (OnePoint.point b false).val, fun _ _ _ => ()⟩

/-- The same quantified Law is evaluated at the unique vertex before any edge test. -/
theorem law_test : (candidate true).law root ∧ ¬ (candidate false).law root :=
  ⟨(inventory.lawful_iff ((candidate true).world root)).mp rfl,
    fun h => Bool.false_ne_true ((inventory.lawful_iff ((candidate false).world root)).mpr h)⟩

end Required

/-- Exchange no longer preserves the predicate when only false is marked. -/
def asymmetric : pairDiagram.Raw :=
  { pairRaw Bool.not with world := fun a =>
    { (pairRaw id).world a with relation := fun _ t => !(t .here) } }

/-- A transposition preserves the empty relation and fails on a singleton relation. -/
theorem preservation_test :
    (pairRaw Bool.not).preserves generator ∧ ¬ asymmetric.preserves generator := by
  refine ⟨(pairSolution Bool.not).valid.2.1 generator, fun h => ?_⟩
  have e := (pairTests.preservation.correct asymmetric).mpr
    (fun i => (only_generator i).symm ▸ h)
  exact List.cons_ne_nil Check.relation [] e

/-- The presentation asks the named generator to equal the stationary path. -/
def relation : Equation R := ⟨root,root,(loop,stationary),rfl,rfl⟩

/-- Even when all generators preserve the primitives the path equation remains necessary. -/
theorem validity_test : pairDiagram.valid R (pairRaw id) ∧ ¬ pairDiagram.valid R (pairRaw Bool.not) := by
  refine ⟨(pairTests.scan.correct _).mp loop_pass, fun h => ?_⟩
  exact List.cons_ne_nil Check.path [] (loop_reject.symm.trans ((pairTests.scan.correct _).mpr h))

/-- The state action of the free transposition violates this specific equation. -/
theorem relation_test :
    (pairRaw id).relation relation ∧ ¬ (pairRaw Bool.not).relation relation := by
  refine ⟨validity_test.1.2.2 _, fun h => validity_test.2 ?_⟩
  refine ⟨(pairSolution Bool.not).valid.1, (pairSolution Bool.not).valid.2.1, fun e => ?_⟩
  have he : e = relation := List.mem_singleton.mp (pairTests.equations.complete e)
  exact he.symm ▸ h

namespace Types

open SortSwap

/-- Use the same two singleton sorts at every vertex of the loop. -/
def diagram : Diagram labels Name V where
  index _ := 𝟭 _
  word _ _ := Interpretation.identity theory
  square f _ := (Category.comp_id (labels.theoryIso f).hom).trans
    (Category.id_comp (labels.theoryIso f).hom).symm

/-- Lift the verified two-sort identity change to the free diagram. -/
def x : diagram.Solution free :=
  ⟨⟨.star, fun _ => node.value.val, fun _ _ a => a⟩, fun _ => node.value.property,
    fun _ => PredicateExamples.Permutation.x.valid.2.2,
    fun e => False.elim e.2.2.property⟩

/-- Vary the declared type map independently of the identity component. -/
def pair (b : Bool) : x.Pair x := (b, fun _ => Node.identity node)

/-- A global sort exchange requires a matching comparison at the vertex. -/
theorem type_test :
    Diagram.Solution.typed (pair false) ∧ ¬ Diagram.Solution.typed (pair true) :=
  ⟨fun _ => rfl, fun h => Bool.false_ne_true (h root)⟩

/-- The loop translation comes from the constant theory functor. -/
def inputs : diagram.FunctorTypes free where
  graph := graph
  equations := freeTests.equations
  chart _ := ⟨(CategoryTheory.Functor.const _).obj theory,rfl⟩

/-- Prescribe the identity sort comparison over the entire fixed graph.
The fixed interpretation and the candidate interpretation are the identity. -/
def prescribed : Diagram.FixedTypes inputs (𝟭 (Shape free)) where
  graph := graph
  route e := Quiver.Path.nil.cons e.2.2
  route_eq _ := rfl
  values := {
    node := fun _ => node
    word := diagram.word .star
    state := fun e => ⟨x.raw.state e,x.valid.2.1 e⟩ }
  lawful e := False.elim e.2.2.property
  pin _ _ := false
  natural p := by
    refine ⟨assembleEdges _ _ (fun _ => Iso.refl theory) (fun e => ?_),fun _ => ?_⟩
    · exact (congrArg (fun h => h ≫ 𝟙 theory) (Category.id_comp (𝟙 theory))).trans
        (congrArg (fun h => 𝟙 theory ≫ h) (Category.id_comp (𝟙 theory))).symm
    · exact (labels.word_id .star).symm

/-- All state components are identities in both trials. Only the sort
comparison of the fixed identification changes. -/
def trial (f : Node.Arrow node node) : (prescribed.fixed eqTest).Raw :=
  ⟨x, fun _ => f⟩

/-- The fixed vertex check detects the exchange before using any
generator equalities. The identity passes all three checks. -/
theorem prescribed_test :
    (prescribed.fixed eqTest).scan.failures (trial (Node.identity node)) = [] ∧
    (prescribed.fixed eqTest).scan.failures (trial swap) = [.fixedTheory] :=
  ⟨rfl,rfl⟩

end Types

/-- Choose the same vertex component between the identity and any free loop. -/
def unchanged (f : Bool → Bool) : (pairSolution id).Pair (pairSolution f) :=
  (𝟙 _, fun a => Node.identity ((pairSolution id).node a))

/-- An identity component between the same objects need not commute with the loop. -/
theorem naturality_test :
    Diagram.Solution.commutes (unchanged id) generator ∧
      ¬ Diagram.Solution.commutes (unchanged Bool.not) generator := by
  have t (f : Bool → Bool) : Diagram.Solution.typed (unchanged f) := fun _ => rfl
  rw [← Diagram.Solution.states_iff _ (t id), ← Diagram.Solution.states_iff _ (t Bool.not)]
  exact ⟨rfl, Bool.false_ne_true⟩

/-- A prescribed identification has to be natural on the fixed generator as well. -/
theorem fixed_generator_test :
    (fixedTest id).commutes generator ∧ ¬ (fixedTest Bool.not).commutes generator := by
  refine ⟨((specified.scan.correct _).mp generator_pass).2 generator, fun h => ?_⟩
  have e := (specified.scan.correct (fixedTest Bool.not)).mpr
    ⟨fun _ => rfl, fun i => (only_generator i).symm ▸ h⟩
  exact List.cons_ne_nil Check.fixedState [] (generator_reject.symm.trans e)

/-- Take the identity action with the prescribed identity identification. -/
def completion : specified.Solution :=
  ⟨fixedTest id, (specified.scan.correct _).mp generator_pass⟩

/-- Both state functions are the exchange, which is its own inverse. -/
def swap (a : V) : (pairSolution id).node a ⟶ (pairSolution id).node a :=
  let x := (pairSolution id).node a
  ⟨𝟙 _, (fun _ => Bool.not, fun _ => Bool.not),
    ((pairLabels.isoScan (𝟙 x.index) x.value x.value).correct _).mp rfl⟩

/-- The identity loop permits the exchange as an ambient automorphism. -/
def symmetry : (pairSolution id) ⟶ (pairSolution id) :=
  let p : (pairSolution id).Pair (pairSolution id) := (𝟙 _, swap)
  have t : Diagram.Solution.typed p := fun _ => rfl
  ⟨p, t, fun e => (Diagram.Solution.states_iff p t e).mp rfl⟩

/-- Literal equality suffices for the one declared theory comparison. -/
def equality : TheoryEquality pairLabels where
  test _ _ := true
  correct _ _ _ _ := iff_of_true rfl rfl

/-- Fixing the identity identification removes this genuine ambient automorphism. -/
theorem fixed_comparison_test :
    completion.fixed completion (𝟙 _) ∧ ¬ completion.fixed completion symmetry := by
  rw [← (completion.inspect completion equality).correct,
    ← (completion.inspect completion equality).correct]
  exact ⟨rfl, List.cons_ne_nil Check.fixedState []⟩

end SHIGURE.FiniteDetermination.Search.DiagramExamples
