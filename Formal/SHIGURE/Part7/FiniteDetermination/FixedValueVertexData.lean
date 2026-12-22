import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueDiagramRuns
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueReduct

/-! # Prescribed vertex structures in diagram completion (Theorem 23.2)

## Implementation notes

Construction 22.1 fixes the entire reduct at each vertex. The action of a
generator on the fixed sorts cannot check this condition at an isolated
vertex. Moreover, the identification of Definition 8.11 is an isomorphism,
so checking one diagram alone would lose literal equality on the other.
Traverse the two given vertex inventories independently, selecting the
prescribed primitive tables by the label at each vertex.

The object procedure adds these tests to admissibility. This preserves the
separate evaluation and comparison procedures of Definition 8.1, including
the input rules that satisfy the groupoid laws only in the fixed mode.
The resulting records use the same diagrams and slots as the input tables.
-/

universe u v w p s t z k l b c m

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type p} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} {F : D.Fixed ι}
variable {σ : I → Signature.{u}} {n : ∀ i, Subsignature (σ i) (L.theory i).signature}
variable {B : Type b}

namespace FixedReduct

variable (r : ∀ i, FixedReduct (L.input i) (n i)) (G : Generators V)

/-- Theorem 23.2, test all primitive families at every vertex of both
presentations. This includes repeated labels and vertices off the fixed shape. -/
def vertexTest (x : F.Solution) : Bool :=
  (G.vertices.values.all fun a =>
    let y := x.raw.ambient.node a
    (r y.index).test y.value.val) &&
  F.graph.vertices.values.all fun a =>
    let y := F.values.node a
    (r y.index).test y.value.val

/-- The two finite traversals check the equalities of Definition 2.2 on the
actual models of the reconstructed functor and the prescribed functor. -/
theorem vertex_test_iff (x : F.Solution) :
    vertexTest r G x = true ↔
      (∀ a, let i := (x.raw.ambient.node a).index
            (n i).val.restrict (x.raw.ambient.diagram.obj (vertex R a)).fiber.obj = (r i).model) ∧
      ∀ a, let i := (F.values.node a).index
           (n i).val.restrict (F.diagram.obj (vertex K a)).fiber.obj = (r i).model := by
  rw [vertexTest, Bool.and_eq_true, all_iff, all_iff]
  exact and_congr
    (forall_congr' fun a => (r (x.raw.ambient.node a).index).test_iff _)
    (forall_congr' fun a => (r (F.values.node a).index).test_iff _)

variable (O : ObjectTests (F.Solution × B))

/-- Combine the fixed primitive data of Construction 22.1 with the input
admissibility rule. Evaluation still sees the original record and witness. -/
def vertexObjects : ObjectTests (F.Solution × B) where
  admissible := {
    condition x :=
      ((∀ a, let y := x.1.raw.ambient.node a
             (r y.index).procedure.condition y.value.val) ∧
       ∀ a, let y := F.values.node a
            (r y.index).procedure.condition y.value.val) ∧ O.admissible.condition x
    test x := vertexTest r G x.1 && O.admissible.test x
    correct x := by
      rw [Bool.and_eq_true]
      exact and_congr (vertex_test_iff r G x.1) (O.admissible.correct x) }
  evaluation := O.evaluation

/-- Theorem 23.2, object criterion. Both the old tests and the two families
of literal reduct equalities are necessary and jointly sufficient. -/
theorem vertex_objects_valid_iff (x : F.Solution × B) :
    (vertexObjects r G O).valid x ↔ O.valid x ∧
      (∀ a, let i := (x.1.raw.ambient.node a).index
            (n i).val.restrict (x.1.raw.ambient.diagram.obj (vertex R a)).fiber.obj = (r i).model) ∧
      ∀ a, let i := (F.values.node a).index
           (n i).val.restrict (F.diagram.obj (vertex K a)).fiber.obj = (r i).model :=
  ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩, fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩⟩

/-- Decide the strengthened criterion by the same finite scan as the run.
No equality test on functors, models or witnesses is required. -/
def vertexObjectsDecidable : DecidablePred (vertexObjects r G O).valid :=
  fun x => decidable_of_iff ((vertexObjects r G O).scan.failures x = [])
    ((vertexObjects r G O).scan.correct x)

end FixedReduct

namespace ValueNames.DiagramLaws

open FixedReduct

variable [Groupoid.{c} B] {d : ValueNames.{u,v,w,m} L} {O : ObjectTests (F.Solution × B)}
variable {C : ∀ x y : F.Solution × B, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2))}

/-- Restrict the groupoid laws of Definition 8.1 to a smaller object set.
The fixed-value hypotheses on the objects and arrows remain available. -/
theorem of_valid_imp (h : d.DiagramLaws O C) {O' : ObjectTests (F.Solution × B)}
    (imp : ∀ x, O'.valid x → O.valid x) : d.DiagramLaws O' C where
  refl hx := h.refl (imp _ hx)
  trans hx hy hz := h.trans (imp _ hx) (imp _ hy) (imp _ hz)
  symm hx hy := h.symm (imp _ hx) (imp _ hy)

/-- The original conditional closure suffices for the full vertex test.
This gives the input to `diagramRestrictions` and the runs of Theorem 23.2. -/
theorem with_vertex_data (h : d.DiagramLaws O C)
    (r : ∀ i, FixedReduct (L.input i) (n i)) (G : Generators V) :
    d.DiagramLaws (vertexObjects r G O) C :=
  h.of_valid_imp fun x hx => ((vertex_objects_valid_iff r G O x).mp hx).1

variable {r : ∀ i, FixedReduct (L.input i) (n i)} {G : Generators V}
variable (h : d.DiagramLaws (vertexObjects r G O) C)
variable (x : (d.diagramRestrictions G (vertexObjects r G O) C h).Record)

/-- Read the original ambient world, retaining the Law check from the
diagram and obtaining its fixed structure from vertex admissibility. -/
@[simps] def ambientAccepted (a : V) : (r (x.data.1.raw.ambient.node a).index).Accepted :=
  let y := x.data.1.raw.ambient.node a
  let hx := ((d.diagram_objects_iff G (vertexObjects r G O) x.data).mp x.valid).1
  ⟨y.value.val,y.value.property,((vertex_objects_valid_iff r G O x.data).mp hx).2.1 a⟩

/-- Read the fixed diagram at its own vertex, using its own Law check
and the second family of reduct equalities from the same record. -/
@[simps] def specifiedAccepted (a : W) : (r (F.values.node a).index).Accepted :=
  let y := F.values.node a
  let hx := ((d.diagram_objects_iff G (vertexObjects r G O) x.data).mp x.valid).1
  ⟨y.value.val,y.value.property,((vertex_objects_valid_iff r G O x.data).mp hx).2.2 a⟩

/-- The fixed model assembled from `ambientAccepted` has precisely the
fiber of the actual ambient functor in Definition 8.11. -/
theorem ambient_native (a : V) :
    ((r (x.data.1.raw.ambient.node a).index).native (h.ambientAccepted x a)).model =
      (x.data.1.raw.ambient.diagram.obj (vertex R a)).fiber := rfl

/-- The fixed model assembled from `specifiedAccepted` has precisely the
fiber of the prescribed functor, including at isolated fixed vertices. -/
theorem specified_native (a : W) :
    ((r (F.values.node a).index).native (h.specifiedAccepted x a)).model =
      (F.diagram.obj (vertex K a)).fiber := rfl

end ValueNames.DiagramLaws

namespace FixedValueExample.Isolated

open Reconstruction FixedReduct

/-- A singleton quiver for checking vertex data in the absence of generators. -/
private inductive Position
  | here
  deriving DecidableEq

/-- Neither diagram has a generator whose action could test the chosen value. -/
private instance : Quiver Position where
  Hom _ _ := Empty

/-- Enumerate the one isolated vertex of Theorem 23.2. -/
private def graph : Generators Position where
  vertices := ⟨[.here],fun a => by cases a; exact .head _⟩
  vertexEq := inferInstance
  arrows _ _ := ⟨[],fun f => nomatch f⟩
  arrowEq _ _ := inferInstanceAs (DecidableEq Empty)

/-- The isolated vertex carries the actual named-choice theory of Theorem 22.2. -/
private def diagram : Diagram labels (Discrete Unit) Position where
  index _ := 𝟭 _
  word _ e := nomatch e.2.2
  square _ e := nomatch e.2.2

/-- The presentation needs no path equations. -/
private def free : HomRel (Paths Position) := fun {_ _} _ _ => False

/-- Fix the vertex with either choice of the named quantity. -/
private def fixedAt (b : Bool) : diagram.Fixed (𝟭 (Shape free)) where
  graph := graph
  route e := nomatch e.2.2
  route_eq e := nomatch e.2.2
  values := {
    node := fun _ => point b
    word := fun e => nomatch e.2.2
    state := fun e => nomatch e.2.2 }
  lawful e := False.elim e.2.2.property
  accept _ _ _ := true
  test _ e := nomatch e.2.2
  correct _ e := nomatch e.2.2

/-- Both the identity and the exchange identify genuine solutions of the
ambient Laws with the given fixed diagram. -/
private def sample {a b : Bool} (f : point a ⟶ point b) : (fixedAt b).Solution :=
  let x : diagram.Solution free :=
    ⟨⟨⟨()⟩,fun _ => world a,fun e => nomatch e.2.2⟩,fun _ => (point a).value.property,
      (fun e => nomatch e.2.2),fun e => False.elim e.2.2.property⟩
  ⟨⟨x,fun _ => f⟩,fun _ => rfl,fun e => nomatch e.2.2⟩

/-- Prescribe the full structure, in particular the nullary value false. -/
private def target (i : Discrete Unit) : FixedReduct (labels.input i) GraphExamples.names :=
  prescribed true

/-- The identity at false succeeds. With the exchange exactly one side
has the wrong value. Reversing it interchanges the two failure locations. -/
theorem vertex_choices :
    vertexTest target graph (sample (𝟙 (point false))) = true ∧
    vertexTest target graph (sample exchange) = false ∧
    vertexTest target graph (sample (Groupoid.inv exchange)) = false :=
  ⟨rfl,rfl,rfl⟩

/-- Require the auxiliary bit in the independent evaluation procedure. -/
private def tests (b : Bool) : ObjectTests ((fixedAt b).Solution × Bool) :=
  vertexObjects target graph ⟨Procedure.free _,⟨fun x => x.2 = true, Prod.snd,fun _ => Iff.rfl⟩⟩

/-- Both identities preserve all named states. Only the one at false
passes the new object rule. A separate evaluation failure remains visible. -/
theorem vertex_admissibility :
    let x := sample (𝟙 (point false))
    let y := sample (𝟙 (point true))
    fixed.DiagramValid x ∧ fixed.DiagramValid y ∧
    (tests false).valid (x,true) ∧ ¬ (tests true).valid (y,true) ∧
    (tests true).scan.failures (y,false) = [.admissible,.evaluation] :=
  ⟨(fixed.diagram_test_iff graph _).mp rfl,(fixed.diagram_test_iff graph _).mp rfl,
    ((tests false).scan.correct _).mp rfl,
    fun h => Bool.false_ne_true (((tests true).admissible.correct _).mpr h.1),rfl⟩

end FixedValueExample.Isolated

end SHIGURE.FiniteDetermination.Search
