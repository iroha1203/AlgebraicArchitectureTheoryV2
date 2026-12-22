import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase

/-! # Enumerating fixed identifications of diagrams (Theorem 23.2)

The fixed graph has its own finite inventory of vertices and generating
arrows. Each generator has a specified finite ambient path inducing its
image. The fixed functor is provided by tables on its graph. There is no
bound on the number of paths and no enumeration of the fixed relations.

## Implementation notes

A generator route computes the restricted state map using the original finite words.
The supplied fixed input is already a diagram of Definition 8.11. Rechecking it by
traversing all relations of its category would require a finiteness hypothesis absent
from Theorem 23.2. Each type can prescribe the projection of the fixed
identification at every vertex. Hence a square test is needed only on permitted
components, even when a fixed edge has a noninvertible interpretation.
-/

universe u v w r s t z k l

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation ConstrainedChanges

variable {I : Type w} [Groupoid.{v} I] (L : Labeling.{u,v,w} I)
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable (W : Type k) [Quiver.{l} W]

/-- The original fixed diagram as finite tables at the specified positions. -/
structure FixedValues where
  /-- Named models of the designated types. -/
  node : W → L.Node
  /-- The operation-word translation on each generating arrow. -/
  word : ∀ e : Generators.Edge W,
    Interpretation (L.theory (node e.1).index) (L.theory (node e.2.1).index)
  /-- The given primitive tables, satisfying the change equations. -/
  state : ∀ e, (L.input (node e.1).index).Maps (L.input (node e.2.1).index)
    (word e) (node e.1).value.val (node e.2.1).value.val

variable {L W} {R : HomRel (Paths V)} {K : HomRel (Paths W)}

namespace FixedValues

variable (d : FixedValues L W)

/-- The fixed edge as a native total arrow. -/
noncomputable def hom (e : Generators.Edge W) : (d.node e.1).obj ⟶ (d.node e.2.1).obj :=
  ((L.input (d.node e.1).index).totalHomEquiv (L.input (d.node e.2.1).index)
    (d.word e) (d.node e.1).value (d.node e.2.1).value (d.state e)).val

/-- The computable tagged action of this fixed edge. -/
def act (e : Generators.Edge W) :=
  (L.input (d.node e.1).index).act (L.input (d.node e.2.1).index)
    (d.word e) (d.state e).val

/-- The native assignment that must respect the given fixed relations. -/
noncomputable def quiver : W ⥤q TotalModel.{u} where
  obj a := (d.node a).obj
  map f := d.hom ⟨_,_,f⟩

end FixedValues

/-- The ambient vertex at which the fixed vertex is evaluated. -/
def atVertex (ι : Shape K ⥤ Shape R) (a : W) : V := (ι.obj (vertex K a)).as

namespace Diagram

variable (D : Diagram L P V) (ι : Shape K ⥤ Shape R)

/-- Independent input for the fixed part of a completion problem. -/
structure Fixed where
  /-- All fixed vertices and named arrows, independently of the ambient inventory. -/
  graph : Generators W
  /-- Each fixed generator has a finite route in the ambient graph. -/
  route : ∀ e : Generators.Edge W, Quiver.Path (atVertex ι e.1) (atVertex ι e.2.1)
  /-- That path represents precisely its specified image. -/
  route_eq : ∀ e, path R (route e) = ι.map (edge K e.2.2)
  /-- The given finite fixed values. -/
  values : FixedValues L W
  /-- These prescribed tables are a diagram on the fixed shape. -/
  lawful : ∀ e : Equation K, (Paths.lift values.quiver).map e.2.2.val.1 =
    (Paths.lift values.quiver).map e.2.2.val.2
  /-- Permitted projections of the identification for the given type.
  A fixed natural isomorphism in the type restricts each component separately. -/
  accept : ∀ (p : P) (a : W),
    ((D.index (atVertex ι a)).obj p ⟶ (values.node a).index) → Bool
  /-- Test for the theory component of a square with permitted endpoints. -/
  test : ∀ (p : P) (e : Generators.Edge W),
    ((D.index (atVertex ι e.1)).obj p ⟶ (values.node e.1).index) →
    ((D.index (atVertex ι e.2.1)).obj p ⟶ (values.node e.2.1).index) → Bool
  /-- On allowed components the test computes equality of the original
  interpretation classes. There is no requirement at rejected components. -/
  correct : ∀ p (e : Generators.Edge W) f g,
    accept p e.1 f = true → accept p e.2.1 g = true → (test p e f g = true ↔
    (Paths.lift (D.theory p)).map (route e) ≫ (L.theoryIso g).hom =
      (L.theoryIso f).hom ≫ Theory.ofInterpretation (values.word e))

namespace Fixed

variable {D ι} (F : D.Fixed ι)

/-- The actual fixed diagram of Definition 8.11. -/
noncomputable def diagram : Shape K ⥤ TotalModel.{u} :=
  lift K F.values.quiver F.lawful

/-- The fixed functor agrees with the original assignment on each named arrow. -/
theorem diagram_edge (e : Generators.Edge W) :
    F.diagram.map (edge K e.2.2) = F.values.hom e :=
  lift_edge K F.values.quiver F.lawful e.2.2

/-- The fixed generating arrow has exactly the original state action. -/
theorem edge_action (e : Generators.Edge W) :
    Total.action (F.diagram.map (edge K e.2.2)) = F.values.act e := by
  rw [F.diagram_edge]
  rfl

/-- The fixed generating arrow has the prescribed base. -/
theorem edge_base (e : Generators.Edge W) :
    (F.diagram.map (edge K e.2.2)).base = Theory.ofInterpretation (F.values.word e) := by
  rw [F.diagram_edge]
  rfl

/-- The fixed identification chooses an allowed type comparison and an actual
isomorphism at each fixed position, before the naturality tests. -/
structure Raw where
  /-- The original completion candidate on the whole shape. -/
  ambient : D.Solution R
  /-- The chosen component including its permitted type. -/
  ident : ∀ a : W, ambient.node (atVertex ι a) ⟶ F.values.node a

/-- The two finite presentations are traversed independently. -/
def candidates (t : D.Tests R) (J : Catalogue I) (C : Catalogue P) : Enumeration F.Raw :=
  letI := F.graph.vertexEq
  recode (sigma (t.enumerate C) fun x => F.graph.vertices.pi fun a =>
    Node.arrows J (x.node (atVertex ι a)) (F.values.node a))
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => ⟨x.ambient,x.ident⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

namespace Raw

variable {F} (x : F.Raw)

/-- The actual naturality equation on a named fixed arrow. -/
def commutes (e : Generators.Edge W) : Prop :=
  (ι ⋙ x.ambient.diagram).map (edge K e.2.2) ≫ (Node.realize (x.ident e.2.1)).hom =
    (Node.realize (x.ident e.1)).hom ≫ F.diagram.map (edge K e.2.2)

/-- The theory component of the same equation, evaluated using the finite input. -/
def typeTest (e : Generators.Edge W) : Bool :=
  F.test x.ambient.raw.tag e (x.ident e.1).1 (x.ident e.2.1).1

/-- Evaluate the given route on every original input. -/
def stateTest (e : Generators.Edge W) : Bool :=
  (D.input x.ambient.raw.tag (atVertex ι e.1)).same (L.input (F.values.node e.2.1).index)
    (Node.forward (x.ident e.2.1) ∘ x.ambient.raw.pathAct (F.route e))
    (F.values.act e ∘ Node.forward (x.ident e.1))

/-- Read the permitted type at a fixed vertex, including isolated vertices. -/
def accepts (a : W) : Bool :=
  F.accept x.ambient.raw.tag a (x.ident a).1

/-- After checking the fixed type, the two tests are jointly sufficient
and necessary for the semantic fixed square. -/
theorem commutes_iff (h : ∀ a, x.accepts a = true) (e : Generators.Edge W) :
    x.commutes e ↔ x.typeTest e = true ∧ x.stateTest e = true := by
  rw [commutes, CategoryTheory.Functor.comp_map, ← F.route_eq e, typeTest, stateTest,
    F.correct x.ambient.raw.tag e (x.ident e.1).1 (x.ident e.2.1).1 (h e.1) (h e.2.1), Inventory.same_iff, Total.eq_iff,
    Total.action_comp, Total.action_comp,
    x.ambient.diagram_action, F.edge_action]
  refine and_congr ?_ Iff.rfl
  change (x.ambient.diagram.map (path R (F.route e))).base ≫
      (Node.realize (x.ident e.2.1)).hom.base =
    (Node.realize (x.ident e.1)).hom.base ≫ (F.diagram.map (edge K e.2.2)).base ↔ _
  rw [x.ambient.diagram_base, Node.realize_base, Node.realize_base, F.edge_base]

end Raw

/-- Check vertices independently of generators, then compare each generator
on both its theory and state components. The former can already follow
from the type of the fixed identification. -/
def scan : Scan (fun x : F.Raw => (∀ a, x.accepts a = true) ∧ ∀ e, x.commutes e) :=
  let vertices := Scan.each (P := fun a (x : F.Raw) => x.accepts a = true)
    F.graph.vertices fun a => Scan.test .fixedTheory (fun x => x.accepts a) (fun _ => Iff.rfl)
  let edges := Scan.each (P := fun e (x : F.Raw) => x.typeTest e = true ∧ x.stateTest e = true)
    F.graph.edges fun e =>
      let th : Scan (fun x : F.Raw => x.typeTest e = true) :=
        Scan.test .fixedTheory (fun x => x.typeTest e) (fun _ => Iff.rfl)
      let st : Scan (fun x : F.Raw => x.stateTest e = true) :=
        Scan.test .fixedState (fun x => x.stateTest e) (fun _ => Iff.rfl)
      th.both st
  (vertices.both edges).iff fun x =>
    ⟨fun h => ⟨h.1, fun e => (x.commutes_iff h.1 e).mpr (h.2 e)⟩,
     fun h => ⟨h.1, fun e => (x.commutes_iff h.1 e).mp (h.2 e)⟩⟩

/-- An enumerated completion with its fixed identification. -/
structure Solution where
  /-- Every component table is retained. -/
  raw : F.Raw
  /-- Every vertex has a permitted type and all generator squares commute. -/
  checks : (∀ a, raw.accepts a = true) ∧ ∀ e, raw.commutes e

/-- The complete finite list of diagrams and their prescribed identifications. -/
def enumerate (t : D.Tests R) (J : Catalogue I) (C : Catalogue P) :
    Enumeration F.Solution :=
  recode (F.scan.solutions (F.candidates t J C))
    { toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.raw,x.checks⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The final fixed search also supplies a complete rejection log on failure. -/
theorem missing_iff (t : D.Tests R) (J : Catalogue I) (C : Catalogue P) :
    F.scan.replay (F.candidates t J C) (F.scan.log (F.candidates t J C)) = true ↔
      IsEmpty F.Solution := by
  rw [Scan.replay_log]
  exact ⟨fun h => ⟨fun x => h ⟨x.raw,x.checks⟩⟩, fun h ⟨x,hx⟩ => h.false ⟨x,hx⟩⟩

namespace Solution

variable {F} (x : F.Solution)

/-- Naturality on all arrows, using the separately specified generators of the fixed graph. -/
noncomputable def identification : ι ⋙ x.raw.ambient.diagram ≅ F.diagram :=
  assembleEdges (ι ⋙ x.raw.ambient.diagram) F.diagram
    (fun a => Node.realize (x.raw.ident a)) x.checks.2

/-- The actual fixed completion in the sense of Definition 8.11. -/
noncomputable def obj : DiagramCompletion ι F.diagram :=
  diagramCompletionObj ι F.diagram x.raw.ambient.diagram x.identification

/-- Definition 8.11 reads the specified comparison unchanged. -/
theorem identification_app (a : W) :
    (fixedIdentification ι F.diagram x.obj).app (vertex K a) = Node.realize (x.raw.ident a) :=
  rfl

end Solution

/-- All components satisfying the specified type of the identification. -/
abbrev Types (x : D.Solution R) :=
  ∀ a : W, {g : (x.node (atVertex ι a)).index ⟶ (F.values.node a).index //
    F.accept x.raw.tag a g = true}

/-- Actual natural isomorphisms, with no generator-level naturality hypothesis.
The independent diagram correspondence supplies every possible ambient object. -/
noncomputable abbrev Native := Σ x : D.Solution R, Σ g : F.Types x,
  {α : ι ⋙ x.diagram ≅ F.diagram //
    ∀ a, (α.app (vertex K a)).hom.base = (L.theoryIso (g a).val).hom}

/-- Retain both the ambient label and all labels on the fixed comparison. -/
noncomputable def toNative (x : F.Solution) : F.Native :=
  ⟨x.raw.ambient, fun a => ⟨(x.raw.ident a).1, x.checks.1 a⟩, x.identification, fun a =>
    Node.realize_base (x.raw.ident a)⟩

/-- Recover the original isomorphism tables from their semantic components. -/
noncomputable def recoverRaw (p : F.Native) : F.Raw :=
  ⟨p.1, fun a => ⟨(p.2.1 a).val, (L.isoEquiv (p.2.1 a).val (p.1.node (atVertex ι a)).value
    (F.values.node a).value).symm ⟨p.2.2.val.app (vertex K a),p.2.2.property a⟩⟩⟩

/-- Readback restores every fixed component exactly. -/
theorem recover_component (p : F.Native) (a : W) :
    Node.realize ((F.recoverRaw p).ident a) = p.2.2.val.app (vertex K a) :=
  congrArg Subtype.val ((L.isoEquiv (p.2.1 a).val (p.1.node (atVertex ι a)).value
    (F.values.node a).value).apply_symm_apply ⟨_,p.2.2.property a⟩)

/-- A native natural identification always passes the fixed checks. -/
noncomputable def recover (p : F.Native) : F.Solution := by
  refine ⟨F.recoverRaw p, fun a => (p.2.1 a).property, fun e => ?_⟩
  unfold Raw.commutes
  rw [F.recover_component, F.recover_component]
  exact p.2.2.val.hom.naturality (edge K e.2.2)

/-- The raw record contains the ambient solution and every chosen vertex comparison, so it
determines the fixed solution. -/
private theorem ext {F : D.Fixed ι} {x y : F.Solution} (e : x.raw = y.raw) : x = y := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change x = y at e
  subst y
  rfl

/-- The fixed search is a bijection onto genuine fixed natural identifications
over all the permitted type labels, including repeated underlying isomorphisms. -/
noncomputable def nativeEquiv : F.Solution ≃ F.Native where
  toFun := F.toNative
  invFun := F.recover
  left_inv x := by
    have same : (F.recoverRaw (F.toNative x)).ident = x.raw.ident := by
      funext a
      exact Node.ext rfl
        (congrArg (fun i : (x.raw.ambient.node (atVertex ι a)).obj ≅ (F.values.node a).obj =>
          Total.action i.hom) (F.recover_component (F.toNative x) a))
    exact ext (congrArg (Raw.mk x.raw.ambient) same)
  right_inv p := by
    apply congrArg (Sigma.mk p.1)
    apply congrArg (Sigma.mk p.2.1)
    apply Subtype.ext
    apply Iso.ext
    apply NatTrans.ext
    funext a
    exact congrArg Iso.hom (F.recover_component p a.as)

end Fixed
end Diagram

end SHIGURE.FiniteDetermination.Search
