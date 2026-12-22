import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationGroupoid
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationPresentation

/-! # Enumerating diagrams on specified finite carriers (Theorem 23.2)

The listed type supplies theories and operation words, including those
of the generating arrows. For each type we traverse the unrestricted
worlds at all vertices and function tables on all generators. The tests
for the finite list of path relations use actual composites of the theory
translations and a recursion on the prescribed paths for their state maps.

## Implementation notes

The test order follows the presentation in §23.1. It is possible to enumerate worlds
and generator tables before checking the relations, even on a shape with infinitely
many arrows. Enumerating functors as input would presuppose a solution of those
equations.
-/

universe u v w r s t z

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation

/-- Run every test in a finite family, including the empty family. -/
def Scan.each {A : Type u} {B : Type v} {P : B → A → Prop} (e : Enumeration B)
    (tests : ∀ b, Scan (P b)) : Scan (fun a => ∀ b, P b a) where
  failures a := e.values.flatMap fun b => (tests b).failures a
  correct a := by
    rw [List.flatMap_eq_nil_iff]
    exact ⟨fun h b => ((tests b).correct a).mp (h b (e.complete b)),
      fun h b _ => ((tests b).correct a).mpr (h b)⟩

variable {I : Type w} [Groupoid.{v} I] (L : Labeling.{u,v,w} I)
variable (P : Type r) [Groupoid.{s} P] (V : Type t) [Quiver.{z} V]

/-- A type assigns a theory to each vertex and an interpretation to each
generator. Comparisons are the specified Chapter 7 squares of such data. -/
structure Diagram where
  /-- Type assignment and the theory comparison at each vertex. -/
  index : V → P ⥤ I
  /-- The chosen translation of each edge, including its operation words. -/
  word : ∀ (p : P) (e : Generators.Edge V),
    Interpretation (L.theory ((index e.1).obj p)) (L.theory ((index e.2.1).obj p))
  /-- The listed type comparisons commute with all prescribed theory translations. -/
  square : ∀ {p q : P} (f : p ⟶ q) (e : Generators.Edge V),
    (L.theoryIso ((index e.1).map f)).hom ≫ Theory.ofInterpretation (word q e) =
      Theory.ofInterpretation (word p e) ≫ (L.theoryIso ((index e.2.1).map f)).hom

namespace Diagram

variable {L P V} (D : Diagram L P V) (R : HomRel (Paths V))

/-- Inventory of the declared carrier at a vertex of this type. -/
abbrev input (p : P) (a : V) := L.input ((D.index a).obj p)

/-- The quiver on theories, before any model is supplied. -/
def theory (p : P) : V ⥤q Theory.{u} where
  obj a := L.theory ((D.index a).obj p)
  map f := Theory.ofInterpretation (D.word p ⟨_,_,f⟩)

/-- The specified presentations supply stopping equality tests for the
finitely many instances of theory equality used in path relations. -/
structure Tests where
  /-- All named vertices and generators of the ambient quiver. -/
  graph : Generators V
  /-- All relations, without enumerating paths not used by those relations. -/
  equations : Enumeration (Equation R)
  /-- The theory-level equality decision for each listed relation. -/
  test : P → Equation R → Bool
  /-- Compare interpretations in the actual quotient, before evaluating any state maps. -/
  correct : ∀ p e, test p e = true ↔
    (Paths.lift (D.theory p)).map e.2.2.val.1 = (Paths.lift (D.theory p)).map e.2.2.val.2

/-- The possible state tables for one edge. -/
abbrev State (p : P) (e : Generators.Edge V) :=
  (D.input p e.1).State (D.input p e.2.1) (D.word p e)

/-- Every independent field of an unrestricted diagram table. -/
structure Raw where
  /-- The declared type fixes the interpretations. -/
  tag : P
  /-- One world at every vertex, including data named by the problem. -/
  world : ∀ a, World (D.input tag a).frame
  /-- An unrestricted state table for every generator. -/
  state : ∀ e, D.State tag e

/-- The ambient finite traversal requires no functors or semantic arrows as input. -/
def candidates (G : Generators V) (K : Catalogue P) : Enumeration D.Raw :=
  letI := G.vertexEq
  recode (sigma K.types fun p => product (G.vertices.pi fun a => (D.input p a).candidates)
    (G.families (Y := D.State p) fun e =>
      (D.input p e.1).states (D.input p e.2.1) (D.word p e)))
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
      invFun := fun x => ⟨x.tag,x.world,x.state⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

namespace Raw

variable {D} (x : D.Raw)

/-- The exact test at the declared vertex. -/
def law (a : V) : Prop := (L.theory ((D.index a).obj x.tag)).Holds (x.world a).model

/-- The primitive forward test at a generator, with no invertibility assumption. -/
def preserves (e : Generators.Edge V) : Prop :=
  ((D.input x.tag e.1).record (D.input x.tag e.2.1) (D.word x.tag e) (x.world e.1)
    (x.world e.2.1) (x.state e)).rawPrimitivePreserves

/-- The state action of one generating edge. -/
def act (e : Generators.Edge V) :=
  (D.input x.tag e.1).act (D.input x.tag e.2.1) (D.word x.tag e) (x.state e)

/-- Compute a composite by traversing just the specified finite path. -/
def pathAct {a b : V} (p : Quiver.Path a b) :
    (D.input x.tag a).Tagged → (D.input x.tag b).Tagged :=
  @Quiver.Path.rec V _ a (fun c _ =>
    (D.input x.tag a).Tagged → (D.input x.tag c).Tagged) id
    (fun _ f t => x.act ⟨_,_,f⟩ ∘ t) b p

variable {R}

/-- Independent constraints for a relation in the presentation. -/
def relation (e : Equation R) : Prop :=
  (Paths.lift (D.theory x.tag)).map e.2.2.val.1 =
    (Paths.lift (D.theory x.tag)).map e.2.2.val.2 ∧
  x.pathAct e.2.2.val.1 = x.pathAct e.2.2.val.2

end Raw

/-- Necessary and sufficient conditions on the raw diagram, before any extra predicates. -/
def valid (x : D.Raw) : Prop :=
  (∀ a, x.law a) ∧ (∀ e, x.preserves e) ∧ ∀ e : Equation R, x.relation e

variable {D R}

/-- Test every law at every vertex. -/
def Tests.laws (t : D.Tests R) : Scan (fun x : D.Raw => ∀ a, x.law a) :=
  Scan.each (P := fun a (x : D.Raw) => x.law a) t.graph.vertices fun a =>
    ⟨fun x => ((D.input x.tag a).lawScan .law).failures (x.world a),
      fun x => ((D.input x.tag a).lawScan .law).correct (x.world a)⟩

/-- Check preservation at every listed edge. -/
def Tests.preservation (t : D.Tests R) : Scan (fun x : D.Raw => ∀ e, x.preserves e) :=
  Scan.each (P := fun e (x : D.Raw) => x.preserves e) t.graph.edges fun e =>
    ⟨fun x => ((D.input x.tag e.1).preservation (D.input x.tag e.2.1)
      (D.word x.tag e) (x.world e.1) (x.world e.2.1)).failures (x.state e),
      fun x => ((D.input x.tag e.1).preservation (D.input x.tag e.2.1)
        (D.word x.tag e) (x.world e.1) (x.world e.2.1)).correct (x.state e)⟩

/-- Compare both the theory components and the state components for every listed relation. -/
def Tests.relations (t : D.Tests R) : Scan (fun x : D.Raw => ∀ e : Equation R, x.relation e) :=
  Scan.each (P := fun e (x : D.Raw) => x.relation e) t.equations fun e =>
    (Scan.test (P := fun x : D.Raw => (Paths.lift (D.theory x.tag)).map e.2.2.val.1 =
      (Paths.lift (D.theory x.tag)).map e.2.2.val.2)
      .theory (fun x => t.test x.tag e) (fun x => t.correct x.tag e)).both
    (Scan.test .path (fun x => (D.input x.tag e.1).same (D.input x.tag e.2.1)
      (x.pathAct e.2.2.val.1) (x.pathAct e.2.2.val.2)) (fun _ => Inventory.same_iff _ _ _ _))

/-- The complete check, with diagnostics for every unsuccessful comparison of tables. -/
def Tests.scan (t : D.Tests R) : Scan (D.valid R) :=
  t.laws.both (t.preservation.both t.relations)

variable (D R)

/-- A complete diagram record with the specified type. -/
structure Solution where
  /-- The original table entry. -/
  raw : D.Raw
  /-- Every required test succeeded. -/
  valid : D.valid R raw

variable {D R}

/-- Enumerate the full collection of successful diagrams. -/
def Tests.enumerate (t : D.Tests R) (K : Catalogue P) : Enumeration (D.Solution R) :=
  recode (t.scan.solutions (D.candidates t.graph K))
    { toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.raw,x.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Nonexistence is checkable without recovering any purported native diagrams. -/
theorem Tests.missing_iff (t : D.Tests R) (K : Catalogue P) :
    t.scan.replay (D.candidates t.graph K) (t.scan.log (D.candidates t.graph K)) = true ↔
      IsEmpty (D.Solution R) := by
  rw [Scan.replay_log]
  exact ⟨fun h => ⟨fun x => h ⟨x.raw,x.valid⟩⟩, fun h ⟨x,hx⟩ => h.false ⟨x,hx⟩⟩


variable (D)

/-- An independent native assignment consists of actual lawful models on the named
carriers and arbitrary semantic arrows over the given word translations. -/
structure NativeData where
  /-- Theory labels of this diagram. -/
  tag : P
  /-- The models, with any chosen slot data. -/
  value : ∀ a, (D.input tag a).Lawful
  /-- The actual total-category arrows on the named generators. -/
  edge : ∀ e : Generators.Edge V, (D.input tag e.1).Over
    (D.input tag e.2.1) (D.word tag e) (value e.1) (value e.2.1)

variable {D}

namespace NativeData

variable (d : D.NativeData)

/-- The original quiver of total models and actual semantic changes. -/
noncomputable def quiver : V ⥤q TotalModel.{u} where
  obj a := (D.input d.tag a).endpoint (d.value a)
  map f := (d.edge ⟨_,_,f⟩).val

/-- Read all component tables from the independent assignment. -/
noncomputable def raw : D.Raw where
  tag := d.tag
  world a := (d.value a).val
  state e := (((D.input d.tag e.1).totalHomEquiv (D.input d.tag e.2.1)
    (D.word d.tag e) (d.value e.1) (d.value e.2.1)).symm (d.edge e)).val

/-- Every read table passes primitive preservation. -/
theorem preserves (e : Generators.Edge V) : d.raw.preserves e :=
  (((D.input d.tag e.1).totalHomEquiv (D.input d.tag e.2.1)
    (D.word d.tag e) (d.value e.1) (d.value e.2.1)).symm (d.edge e)).property

/-- The semantic state action is exactly the one read off the generator. -/
theorem action (e : Generators.Edge V) : Total.action (d.edge e).val = d.raw.act e := by
  let h := (D.input d.tag e.1).totalHomEquiv (D.input d.tag e.2.1)
    (D.word d.tag e) (d.value e.1) (d.value e.2.1)
  exact congrArg (fun f => Total.action f.val) (h.apply_symm_apply (d.edge e)).symm

/-- The semantic theory component of any composite is the composite of the specified words. -/
theorem path_base {a b : V} (p : Quiver.Path a b) :
    ((Paths.lift d.quiver).map p).base = (Paths.lift (D.theory d.tag)).map p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [Paths.lift_cons, Paths.lift_cons]
    exact congrArg₂ (fun h k => h ≫ k) ih (d.edge ⟨_,_,f⟩).property

/-- The semantic action of every path is computed by the finite recursion. -/
theorem path_action {a b : V} (p : Quiver.Path a b) :
    Total.action ((Paths.lift d.quiver).map p) = d.raw.pathAct p := by
  induction p with
  | nil => exact Total.action_id (d.quiver.obj a)
  | cons p f ih =>
    rw [Paths.lift_cons, Total.action_comp, ih]
    exact congrArg (· ∘ d.raw.pathAct p) (d.action ⟨_,_,f⟩)

/-- The path comparison is exactly equality of the original arrows. -/
theorem relation_iff (e : Equation R) : d.raw.relation e ↔
    (Paths.lift d.quiver).map e.2.2.val.1 = (Paths.lift d.quiver).map e.2.2.val.2 := by
  rw [Total.eq_iff, d.path_base, d.path_base, d.path_action, d.path_action]
  rfl

/-- Existence of a diagram inducing these data is equivalent to passing all tests. -/
theorem passes_iff : D.valid R d.raw ↔
    ∃ X : Shape R ⥤ TotalModel.{u}, read R X = d.quiver := by
  constructor
  · intro h
    exact ⟨lift R d.quiver (fun e => (d.relation_iff e).mp (h.2.2 e)),
      Paths.lift_spec d.quiver⟩
  · rintro ⟨X,h⟩
    refine ⟨fun a => (d.value a).property, d.preserves, fun e => (d.relation_iff e).mpr ?_⟩
    rw [← h]
    exact read_equation R X e

end NativeData


namespace Solution

variable (x : D.Solution R)

/-- The recovered vertex, including its finite type and all its native state data. -/
def node (a : V) : L.Node :=
  ⟨(D.index a).obj x.raw.tag, x.raw.world a, x.valid.1 a⟩

/-- Reconstruct an actual native model at each vertex and every generating arrow. -/
noncomputable def data : D.NativeData where
  tag := x.raw.tag
  value a := (x.node a).value
  edge e := (D.input x.raw.tag e.1).totalHomEquiv (D.input x.raw.tag e.2.1)
    (D.word x.raw.tag e) (x.node e.1).value (x.node e.2.1).value
    ⟨x.raw.state e,x.valid.2.1 e⟩

/-- No part of the table is changed by semantic recovery. -/
theorem data_raw : x.data.raw = x.raw := by
  rcases x with ⟨⟨p,w,f⟩,hl,hp,hr⟩
  refine congrArg (Raw.mk p w) (funext fun e => ?_)
  exact congrArg Subtype.val (((D.input p e.1).totalHomEquiv (D.input p e.2.1)
    (D.word p e) ⟨w e.1, hl e.1⟩ ⟨w e.2.1, hl e.2.1⟩).symm_apply_apply ⟨f e, hp e⟩)

/-- The checked equations imply every defining equation of the semantic diagram. -/
theorem equation (e : Equation R) :
    (Paths.lift x.data.quiver).map e.2.2.val.1 =
      (Paths.lift x.data.quiver).map e.2.2.val.2 := by
  rw [← x.data.relation_iff, x.data_raw]
  exact x.valid.2.2 e

/-- Reconstruction in the original diagram category, on every quotient arrow. -/
noncomputable def diagram : Shape R ⥤ TotalModel.{u} :=
  lift R x.data.quiver x.equation

/-- Recover the same assignment on all named generators. -/
theorem read_diagram : read R x.diagram = x.data.quiver :=
  Paths.lift_spec x.data.quiver

/-- The semantic restriction to one named edge is precisely the reconstructed arrow. -/
theorem diagram_edge (e : Generators.Edge V) :
    x.diagram.map (edge R e.2.2) = (x.data.edge e).val :=
  lift_edge R x.data.quiver x.equation e.2.2

/-- The action of the semantic composite is the tabulated action for any specified path. -/
theorem diagram_action {a b : V} (p : Quiver.Path a b) :
    Total.action (x.diagram.map (path R p)) = x.raw.pathAct p := by
  change Total.action ((Paths.lift x.data.quiver).map p) = x.raw.pathAct p
  induction p with
  | nil => exact Total.action_id (x.data.quiver.obj a)
  | cons p f ih =>
    rw [Paths.lift_cons, Total.action_comp, ih]
    rfl

/-- The interpretation of a composite is computed independently of the state table. -/
theorem diagram_base {a b : V} (p : Quiver.Path a b) :
    (x.diagram.map (path R p)).base = (Paths.lift (D.theory x.raw.tag)).map p :=
  x.data.path_base p

/-- Any semantic generator assignment giving a diagram is listed by the search.
The witness `h` certifies the raw candidate as a solution of the specified relations.
Once that solution exists, the inverse on each generator depends only on the actual
arrow, by the Part 1 Hom equivalence. -/
theorem recover (d : D.NativeData) (h : D.valid R d.raw) :
    (⟨d.raw,h⟩ : D.Solution R).data = d := by
  rcases d with ⟨p,v,f⟩
  refine congrArg (NativeData.mk p v) (funext fun e => ?_)
  exact ((D.input p e.1).totalHomEquiv (D.input p e.2.1)
    (D.word p e) (v e.1) (v e.2.1)).apply_symm_apply (f e)

end Solution

variable (D R)

/-- Independent original diagrams, together with their named carriers and translations. -/
noncomputable abbrev Native :=
  Σ d : D.NativeData, {X : Shape R ⥤ TotalModel.{u} // read R X = d.quiver}

/-- A successful table determines the diagram candidate including its proof of validity. -/
private theorem same_raw {x y : D.Solution R} (e : x.raw = y.raw) : x = y := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change x = y at e
  subst y
  rfl

/-- For the native output, the type and the tuple of semantic data determine the relation
witnesses by proof irrelevance. -/
private theorem same_native {a b : D.Native R} (d : a.1 = b.1) (h : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,x,hx⟩
  rcases b with ⟨b,y,hy⟩
  change a = b at d
  change x = y at h
  subst b y
  rfl

/-- Exact correspondence in Theorem 23.2 for the ambient diagram. Diagrams
with different type or witness labels are not identified by this construction. -/
noncomputable def nativeEquiv : D.Solution R ≃ D.Native R where
  toFun x := ⟨x.data,x.diagram,x.read_diagram⟩
  invFun y := ⟨y.1.raw,y.1.passes_iff.mpr ⟨y.2.val,y.2.property⟩⟩
  left_inv x := same_raw D R x.data_raw
  right_inv y := by
    rcases y with ⟨d,X,h⟩
    let x : D.Solution R := ⟨d.raw,d.passes_iff.mpr ⟨X,h⟩⟩
    have hd : x.data = d := Solution.recover d x.valid
    have hx : x.diagram = X :=
      (unique R x.data.quiver x.equation X (h.trans (congrArg NativeData.quiver hd).symm)).symm
    exact same_native D R hd hx


end Diagram

end SHIGURE.FiniteDetermination.Search
