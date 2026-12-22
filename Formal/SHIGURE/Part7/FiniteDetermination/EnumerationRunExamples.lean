import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramTypes
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationExamples

/-! # Executing both finite-carrier searches of Theorem 23.2

The common signature has a unary predicate and a partial unary operation.
The one-point carrier has four possible tables before any identification.
The endpoint problem fixes the source and tests the target predicate.
The diagram problem fixes a vertex of a presented loop, whose generating
edge is required to act by the identity. Both problems use a witness with
two possible self-correspondences, only one of which is accepted.

## Implementation notes

The endpoint and diagram algorithms of Theorem 23.2 start with raw Boolean tables. Use
a named loop to distinguish a path-relation failure from a failed naturality square.
Testing a discrete shape alone would never exercise either branch of the rejection
log.
-/

namespace SHIGURE.FiniteDetermination.Search.Executions

open CategoryTheory Observation Labeling Presentation Examples

/-- Exactly the original one-element carrier. -/
def single : Enumeration Unit := ⟨[()],fun _ => .head _⟩

/-- The one-sort inventory used by both positive and negative evaluations. -/
private def labels := OnePoint.labels single

/-- The unique permitted type. -/
private def one := Discrete.mk ()

/-- The whole finite type groupoid, containing only the identity comparison. -/
private def catalogue : Catalogue (Discrete Unit) where
  types := ⟨[one],fun x => by rcases x with ⟨⟨⟩⟩; exact .head _⟩
  typeEq := fun x y => isTrue (Subsingleton.elim x y)
  comparisons x y :=
    ⟨[eqToHom (Subsingleton.elim x y)], fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  equal _ _ f g := isTrue (Subsingleton.elim f g)

/-- Both projected interpretation names always denote the identity. -/
private def eqTest : TheoryEquality labels where
  test _ _ := true
  correct _ _ _ _ := iff_of_true rfl rfl

/-- Fixed input with an empty relation and nowhere-defined partial operation. -/
private def point : labels.Node := ⟨one, OnePoint.world single false false ()⟩

/-- Each record carries two witness names, with the first one selected. -/
private abbrev Named := Choice (fun _ : Unit => Bool)

/-- One auxiliary record has two candidate correspondences, obtained by
enumerating all function tables in both directions. -/
private def witnesses : Batch Named :=
  Choice.batch single (fun _ => ⟨[false,true],fun b => by cases b <;> simp⟩)
    (fun _ => inferInstanceAs (DecidableEq Bool))

/-- Both correspondences are present before any admissibility conditions. -/
theorem witness_count :
    (witnesses.arrows ⟨()⟩ ⟨()⟩).values.length = 2 := rfl

/-- A raw correspondence acts on the two possible witness names. -/
private def names {x y : Named} (f : x ⟶ y) : Bool ≃ Bool := f

/-- Take a specified observation bit as the entire criterion. -/
private def check {A : Type} (b : A → Bool) : Procedure A :=
  ⟨fun a => b a = true,b,fun _ => Iff.rfl⟩

/-- The object must satisfy a Boolean observation and agree with the requested output.
The nonidentity correspondence is discarded by the independent witness check. -/
def filters {A : Type} [Groupoid.{0} A] (observe : A → Bool) (want : Bool) :
    Restrictions A Named where
  objects := ⟨check (fun x => observe x.1), check (fun x => observe x.1 == want)⟩
  compare _ _ := ⟨Procedure.free _,Procedure.free _,
    ⟨fun p => (names p.2) false = false,
      fun p => !((names p.2) false),
      fun p => iff_of_eq (Bool.not_eq_true' ((names p.2) false))⟩⟩
  refl _ := ⟨True.intro,True.intro,rfl⟩
  trans _ _ _ f g hf hg := by
    refine ⟨True.intro,True.intro,?_⟩
    change (names g.2) ((names f.2) false) = false
    have hf' : (names f.2) false = false := hf.2.2
    rw [hf']
    exact hg.2.2
  symm _ _ f h := by
    refine ⟨True.intro,True.intro,?_⟩
    change (names f.2).symm false = false
    have hf : (names f.2) false = false := h.2.2
    exact (names f.2).symm_apply_eq.mpr hf.symm

/-- The candidate map lies over the identity word translation. -/
def step : Steps labels (Discrete Unit) where
  src := 𝟭 _
  tgt := 𝟭 _
  word _ := Interpretation.identity OnePoint.theory
  square _ := rfl

/-- Test the actual unary relation on the target of the change. -/
def targetBit (x : Conditional (step.atSide .source) point) :=
  x.step.raw.b.relation () (Assignment.cons () Assignment.empty)

/-- The full search is parameterized only by the requested observation. -/
def endpointRun (want : Bool) :=
  conditional step .source point catalogue catalogue eqTest witnesses (filters targetBit want)

/-- Opposite observation bits cannot meet both independently tested conditions. -/
private theorem inconsistent {A : Type} [Groupoid.{0} A] (b : A → Bool) :
    IsEmpty (filters b false).Record := by
  refine ⟨fun x => ?_⟩
  have hx : b x.data.1 = true := x.valid.1
  have h : (b x.data.1 == false) = true := x.valid.2
  rw [hx] at h
  exact Bool.false_ne_true h

/-- The finite search has the reported negative outcome for any empty result type. -/
private theorem negative {A : Type} [Groupoid.{0} A] (r : Run A) (h : IsEmpty A) :
    r.solve.positive = false :=
  Bool.eq_false_iff.mpr fun k => (r.solve_iff.mp k).elim h.false

/-- Build each of the two partial-domain choices directly from the primitive tables. -/
private def sample (p : Bool) : Conditional (step.atSide .source) point :=
  let raw : step.Raw := ⟨one,point.value.val,(OnePoint.world single true p ()).val,
    fun _ _ => ()⟩
  ⟨⟨raw,(step.scan.correct raw).mp (by cases p <;> rfl)⟩,Node.identity point⟩

/-- The positive endpoint record retains its chosen partial-domain bit. -/
def accepted (p : Bool) : (filters targetBit true).Record :=
  ⟨(sample p,⟨()⟩),rfl,rfl⟩

/-- Both choices of the target domain belong to the returned list. -/
theorem endpoint_included (p : Bool) :
    accepted p ∈ (endpointRun true).output.objects.values :=
  (endpointRun true).output.objects.complete _

/-- The two retained tables can be distinguished on their actual partial output. -/
theorem endpoint_distinct : accepted true ≠ accepted false := by
  intro h
  exact (Ne.symm Bool.false_ne_true) (congrArg (fun x : (filters targetBit true).Record =>
    (x.data.1.step.raw.b.partialOp () (Assignment.cons () Assignment.empty)).isSome) h)

/-- The actual selected record gives a positive output. -/
theorem endpoint_found : (endpointRun true).solve.positive = true :=
  (endpointRun true).solve_iff.mpr ⟨accepted true⟩

/-- The contradictory evaluation yields a negative answer. -/
theorem endpoint_absent : (endpointRun false).solve.positive = false :=
  negative _ (inconsistent targetBit)

/-- Recompute every structural, fixed and evaluation test from the original input. -/
theorem endpoint_replay :
    (endpointRun false).replay (endpointRun false).certificate = true :=
  (endpointRun false).check_certificate.mpr (inconsistent targetBit)

/-- The requested evaluation accounts for rejecting this particular primitive table. -/
theorem endpoint_failure :
    (filters targetBit false).objects.scan.failures (sample true,⟨()⟩) = [.evaluation] := rfl

/-- Locate the rejection of the actual candidate in the final traversal. -/
private theorem failure_position {I P B : Type} [Groupoid.{0} I] [Groupoid.{0} P]
    [Groupoid.{0} B] {L : Labeling.{0} I} (S : Steps L P) (side : Side) (a : L.Node)
    (J : Catalogue I) (C : Catalogue P) (t : TheoryEquality L) (w : Batch B)
    (d : Restrictions (Conditional (S.atSide side) a) B)
    (x : Conditional (S.atSide side) a × B) (h : d.objects.scan.failures x = [.evaluation]) :
    ∃ i : Nat, (conditional S side a J C t w d).finalLog[i]? = some [.evaluation] := by
  let c := Conditional.enumerate (S.atSide side) a J (S.enumerate C)
  obtain ⟨i,_,hi⟩ := d.objects.scan.position (product c w.objects) x
  exact ⟨i.val,hi.trans (congrArg some h)⟩

/-- The same rejection occurs at its own traversal position in the final log. -/
theorem endpoint_failure_code :
    ∃ i : Nat, (endpointRun false).finalLog[i]? = some [.evaluation] :=
  failure_position step .source point catalogue catalogue eqTest witnesses
    (filters targetBit false) (sample true,⟨()⟩) endpoint_failure

/-- An omitted block of failures cannot be used as a certificate. -/
theorem endpoint_forged : (endpointRun false).replay ([],[]) = false := rfl

/-- The single vertex of the ambient quiver. -/
structure V where
  value : Unit
  deriving DecidableEq

/-- Independently declare the single fixed vertex. -/
private structure W where
  value : Unit
  deriving DecidableEq

/-- The sole generating arrow gives a loop at the ambient vertex. -/
instance : Quiver V where Hom _ _ := Unit
/-- The fixed shape has no generating arrow, so only its vertex is prescribed. -/
private instance : Quiver W where Hom _ _ := Empty

/-- The ambient vertex at which the loop is based. -/
def root : V := ⟨()⟩

/-- The only fixed vertex. -/
private def mark : W := ⟨()⟩

/-- The length-one path of the ambient graph. -/
def loop : Quiver.Path root root := Quiver.Path.nil.cons ()

/-- The empty path based at the same ambient vertex. -/
def stationary : Quiver.Path root root := Quiver.Path.nil

/-- The generator is explicitly identified with the empty path. -/
def R : HomRel (Paths V) := fun {_ _} p q => p = loop ∧ q = stationary

/-- No relations are needed between the independent fixed generators. -/
private def K : HomRel (Paths W) := fun {_ _} _ _ => False

/-- One vertex and one named loop. -/
def graph : Generators V where
  vertices := ⟨[root], fun x => List.mem_singleton.mpr (by cases x; rfl)⟩
  vertexEq := inferInstance
  arrows _ _ := single
  arrowEq _ _ := inferInstanceAs (DecidableEq Unit)

/-- The loop uses exactly the identity interpretation of the original theory. -/
private def diagram : Diagram labels (Discrete Unit) V where
  index _ := 𝟭 _
  word _ _ := Interpretation.identity OnePoint.theory
  square _ _ := rfl

/-- Only one path pair is traversed, even though the free path category is infinite. -/
private def ambientTypes : diagram.FunctorTypes R where
  graph := graph
  equations := {
    values := [⟨root,root,(loop,stationary),rfl,rfl⟩]
    complete := by
      rintro ⟨a,b,⟨p,q⟩,hp,hq⟩
      change p = loop at hp
      change q = stationary at hq
      subst p q
      exact .head _ }
  chart _ := ⟨(CategoryTheory.Functor.const _).obj OnePoint.theory,rfl⟩

/-- These tests use only the specified functor for the theory of the loop. -/
private def tests : diagram.Tests R := ambientTypes.tests

/-- The separate fixed vertex specifies the underlying object of the loop. -/
private def inclusion : Shape K ⥤ Shape R :=
  (CategoryTheory.Functor.const _).obj (vertex R root)

/-- There are no named fixed arrows. The fixed model is still checked in both directions. -/
private def pinned : Diagram.FixedTypes ambientTypes inclusion where
  graph := {
    vertices := ⟨[mark],fun x => List.mem_singleton.mpr (by cases x; rfl)⟩
    vertexEq := inferInstance
    arrows := fun _ _ => ⟨[],fun f => nomatch f⟩
    arrowEq := fun _ _ => inferInstanceAs (DecidableEq Empty) }
  route e := nomatch e.2.2
  route_eq e := nomatch e.2.2
  values := {
    node := fun _ => point
    word := fun e => nomatch e.2.2
    state := fun e => nomatch e.2.2 }
  lawful e := False.elim e.2.2.property
  pin _ _ := eqToHom (Subsingleton.elim _ _)
  natural _ := ⟨assembleEdges _ _ (fun _ => Iso.refl OnePoint.theory)
    (fun e => nomatch e.2.2),fun _ => rfl⟩

/-- The vertex condition is compiled from its prescribed theory comparison. -/
private def fixed : diagram.Fixed inclusion := pinned.fixed eqTest

/-- The requested evaluation tests the partial-operation table at the fixed vertex. -/
private def absentDomain (x : fixed.Solution) : Bool :=
  !((x.raw.ambient.raw.world root).partialOp () (Assignment.cons () Assignment.empty)).isSome

/-- Request a value of the domain observation and execute the entire completion search. -/
def diagramRun (want : Bool) :=
  pinned.run eqTest catalogue catalogue witnesses (filters absentDomain want)

/-- Compute the loop constraint on the prescribed empty table. -/
private def loopValue : diagram.Solution R :=
  let raw : diagram.Raw := ⟨one,fun _ => point.value.val,fun _ _ _ => ()⟩
  ⟨raw,(tests.scan.correct raw).mp rfl⟩

/-- The specified vertex is identified by the identity comparison. -/
private def designated : fixed.Solution :=
  let raw : fixed.Raw := ⟨loopValue,fun _ => Node.identity point⟩
  ⟨raw,(fixed.scan.correct raw).mp rfl⟩

/-- This fixed completion meets the domain condition and carries its chosen witness. -/
private def marked : (filters absentDomain true).Record :=
  ⟨(designated,⟨()⟩),rfl,rfl⟩

/-- The accepted diagram with its fixed identification exists. -/
theorem diagram_found : (diagramRun true).solve.positive = true :=
  (diagramRun true).solve_iff.mpr ⟨marked⟩

/-- The bijection exchanging the witness names moves the designated one. -/
def exchange : (⟨()⟩ : Named) ⟶ ⟨()⟩ :=
  (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)

/-- The second possible correspondence fails precisely the witness condition. -/
theorem diagram_witness_reject :
    ((filters absentDomain true).compare marked.data marked.data).scan.failures
      (𝟙 designated,exchange) = [.witness] := rfl

/-- The identity comparison is in the returned list. -/
theorem diagram_arrow :
    𝟙 marked ∈ ((diagramRun true).output.arrows marked marked).values :=
  ((diagramRun true).output.arrows marked marked).complete _

/-- The composition table retains its actual identity composite. -/
theorem diagram_composition :
    ⟨marked,marked,marked,𝟙 marked,𝟙 marked,𝟙 marked ≫ 𝟙 marked⟩ ∈
      (diagramRun true).output.compositions :=
  (diagramRun true).output.complete _ _

/-- Demanding a defined partial value contradicts the given fixed record. -/
theorem diagram_absent : (diagramRun false).solve.positive = false :=
  negative _ (inconsistent absentDomain)

/-- All fixed-component, fixed-path and final tests can be replayed on this input. -/
theorem diagram_replay :
    (diagramRun false).replay (diagramRun false).certificate = true :=
  (diagramRun false).check_certificate.mpr (inconsistent absentDomain)

/- Two-state tests separate failure on an ambient path equation from failure
of naturality on a genuinely nonempty fixed list of generating arrows. -/

/-- The same signature on a two-state carrier. -/
def pairLabels := OnePoint.labels
  (⟨[false,true],fun b => by cases b <;> simp⟩ : Enumeration Bool)

/-- There is now a nonidentity permutation of the available states. -/
def pairDiagram : Diagram pairLabels (Discrete Unit) V where
  index _ := 𝟭 _
  word _ _ := Interpretation.identity OnePoint.theory
  square _ _ := rfl

/-- Empty relation and domain let any function pass the preservation tests. -/
def pairRaw (f : Bool → Bool) : pairDiagram.Raw where
  tag := one
  world _ := (OnePoint.world (X := Bool) ⟨[false,true],fun b => by cases b <;> simp⟩
    false false false).val
  state _ _ := f

/-- The path equation still constrains the state action of the loop. -/
def pairTests : pairDiagram.Tests R where
  graph := graph
  equations := tests.equations
  test := tests.test
  correct := tests.correct

/-- The identity state function satisfies the loop relation. -/
theorem loop_pass : pairTests.scan.failures (pairRaw id) = [] := rfl

/-- The transposition preserves every primitive symbol, but fails the path equation. -/
theorem loop_reject : pairTests.scan.failures (pairRaw Bool.not) = [.path] := rfl

/-- In the free category this same loop may act by any function. -/
def free : HomRel (Paths V) := fun {_ _} _ _ => False

/-- There is no relation to check before fixing the generator action. -/
def freeTests : pairDiagram.Tests free where
  graph := graph
  equations := ⟨[],fun e => False.elim e.2.2.property⟩
  test _ e := False.elim e.2.2.property
  correct _ e := False.elim e.2.2.property

/-- The two admissible loop actions are actual diagrams on the free shape. -/
def pairSolution (f : Bool → Bool) : pairDiagram.Solution free :=
  ⟨pairRaw f,(freeTests.scan.correct _).mp rfl⟩

/-- Fix the entire free shape and the identity action on its generator. -/
def specified : pairDiagram.Fixed (𝟭 (Shape free)) where
  graph := graph
  route e := Quiver.Path.nil.cons e.2.2
  route_eq _ := rfl
  values := {
    node := (pairSolution id).node
    word := pairDiagram.word one
    state := fun e => ⟨(pairRaw id).state e,(pairSolution id).valid.2.1 e⟩ }
  lawful e := False.elim e.2.2.property
  accept _ _ _ := true
  test _ _ _ _ := true
  correct _ _ _ _ _ _ := iff_of_true rfl
    (congrArg (fun h => h ≫ 𝟙 OnePoint.theory) (Category.id_comp (𝟙 OnePoint.theory)))

/-- Keep the same identity component on the fixed vertex for both actions. -/
def fixedTest (f : Bool → Bool) : specified.Raw :=
  ⟨pairSolution f,fun a => Node.identity ((pairSolution id).node a)⟩

/-- The fixed generator accepts the prescribed loop action. -/
theorem generator_pass : specified.scan.failures (fixedTest id) = [] := rfl

/-- Vertex isomorphisms alone would miss this violation of fixed naturality. -/
theorem generator_reject :
    specified.scan.failures (fixedTest Bool.not) = [.fixedState] := rfl

end SHIGURE.FiniteDetermination.Search.Executions
