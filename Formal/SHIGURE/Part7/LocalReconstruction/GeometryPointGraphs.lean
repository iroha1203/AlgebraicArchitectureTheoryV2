import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReconstruction

/-! # Mixed graph composition for all six layers (Example 22.2b)

A comparison acts on every named point. In particular an operation remembers its
endpoints, a law input its index, and a local datum its context and coordinate.
This allows a single finite query to mention all of them, including failed matches.

## Implementation notes

Use a dependent sum of point types. Taking a disjoint sum of untyped labels
would lose the change of index on fibers. Only the forward directions enter this
graph. The raw equality convention acts by its canonical transport, the explicit
convention by the supplied bijections. The inverse slots stay in the original
comparison tables, as required also when the context map is not invertible.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {L : Type u} {m : Mode} {glue : Bool}

/-- All the primitive carriers acted upon by a geometry comparison. -/
inductive Point (D : Declarations.{u,v} L) : Type (max u v)
  /-- A source point. -/
  | source (x : D.Source)
  /-- An Atom. -/
  | atom (x : D.Atom)
  /-- A structure object. -/
  | object (x : D.Object)
  /-- An operation with its two endpoints. -/
  | operation (i j : D.Object) (x : D.Op i j)
  /-- A law index. -/
  | law (i : D.law.Index)
  /-- A law input. -/
  | input (i : D.law.Index) (x : D.law.Input i)
  /-- A term at a law. -/
  | term (i : D.law.Index) (x : D.law.Term i)
  /-- A result of term evaluation. -/
  | result (i : D.law.Index) (x : D.law.Result i)
  /-- A detector name. -/
  | detector (i : D.law.Index) (x : D.law.Detector i)
  /-- A functional quantity name. The value identification is only existential. -/
  | quantity (i : D.law.Quantity)
  /-- A predicate quantity name. -/
  | predicate (i : D.law.Predicate)
  /-- A signature axis. -/
  | signature (i : D.law.Axis)
  /-- A signature coordinate. -/
  | coordinate (i : D.law.Axis) (x : D.law.Coordinate i)
  /-- A context name. -/
  | context (i : D.Ctx)
  /-- A context arrow with its endpoints. -/
  | arrow (i j : D.Ctx) (x : D.Arrow i j)
  /-- An observable ring element. -/
  | observable (i : D.Ctx) (x : D.Obs i)
  /-- A coefficient. -/
  | coefficient (x : D.Coeff)
  /-- A raw variable. -/
  | variableName (i : D.Ctx) (x : (D.chart i).Coord)
  /-- Local data typed at that particular variable. -/
  | datum (i : D.Ctx) (x : (D.chart i).Coord) (y : (D.chart i).LocalData x)
  /-- A relation name, even if other names give the same polynomial. -/
  | relation (i : D.Ctx) (x : (D.chart i).Relation)
  /-- A point of a support. -/
  | support (i : D.Ctx) (x : D.real.Support i)
  /-- A realized axis. -/
  | axis (i : D.Ctx) (x : D.real.Axis i)
  /-- A realized observable. -/
  | realized (i : D.Ctx) (x : D.real.Observable i)

namespace Components

variable {X Y Z : Record.{u,v} m glue L}

/-- Use the coefficient ring reconstructed at each endpoint when evaluating its raw slots. -/
local instance endpointRing (A : Record.{u,v} m glue L) : CommRing A.names.Coeff :=
  A.data.ring

/-- Apply every primitive comparison before asking any preservation question. -/
def move (a : Components X Y) : Point X.names → Point Y.names
  | .source x => .source (a.base.source x)
  | .atom x => .atom (a.base.atom x)
  | .object i => .object (a.base.objects.obj i)
  | .operation i j x =>
      .operation (a.base.objects.obj i) (a.base.objects.obj j) (a.base.objects.map x)
  | .law i => .law (a.law.index i)
  | .input i x => .input (a.law.index i) (a.law.input i x)
  | .term i x => .term (a.law.index i) (a.law.term i x)
  | .result i x => .result (a.law.index i) (a.law.result i x)
  | .detector i x => .detector (a.law.index i) (a.law.detector i x)
  | .quantity i => .quantity (a.law.quantity i)
  | .predicate i => .predicate (a.law.predicate i)
  | .signature i => .signature (a.law.axis i)
  | .coordinate i x => .coordinate (a.law.axis i) (a.law.coordinate i x)
  | .context i => .context (a.context.arrows.obj i)
  | .arrow i j x =>
      .arrow (a.context.arrows.obj i) (a.context.arrows.obj j) (a.context.arrows.map x)
  | .observable i x => .observable (a.context.arrows.obj i) (a.context.observable i x)
  | .coefficient x => .coefficient (a.raw.coefficient x)
  | .variableName i x => .variableName (a.context.arrows.obj i) ((a.raw.atChart i).variableMap x)
  | .datum i x y => .datum (a.context.arrows.obj i) ((a.raw.atChart i).variableMap x)
      ((a.raw.atChart i).data x y)
  | .relation i x => .relation (a.context.arrows.obj i) ((a.raw.atChart i).relation x)
  | .support i x => .support (a.context.arrows.obj i) (m.apply (a.realization.support i) x)
  | .axis i x => .axis (a.context.arrows.obj i) (m.apply (a.realization.axis i) x)
  | .realized i x =>
      .realized (a.context.arrows.obj i) (m.apply (a.realization.observable i) x)

/-- Even the fixed raw convention acts identically at each point of an identity. -/
theorem move_identity (X : Record.{u,v} m glue L) (x : Point X.names) :
    (identity X).move x = x := by
  cases m <;> cases x <;> rfl

/-- Dependent transport in the fixed convention agrees with composing the two point maps. -/
theorem move_comp (a : Components X Y) (b : Components Y Z) (x : Point X.names) :
    (a.comp b).move x = b.move (a.move x) := by
  cases x <;> try rfl
  all_goals simp only [move]
  all_goals first
    | rw [show (a.comp b).raw = a.raw.comp b.raw from rfl, RawMap.atChart_comp]; rfl
    | cases m <;> rfl

end Components

namespace LocalRecord

variable {X Y Z : LocalRecord.{u,v} m glue L}

/-- One table on all pairs of typed points, including pairs from different layers. -/
def pointGraph (f : X ⟶ Y) : FunctionGraph (Point X.realize.names) (Point Y.realize.names) :=
  FunctionGraph.ofFun ((Components.rows X.realize Y.realize).assemble f.val).move

/-- The single joint query agrees with the assembled comparison in each of the six layers. -/
theorem point_slot (f : X ⟶ Y) (x : Point X.realize.names) (y : Point Y.realize.names) :
    (pointGraph f).graph () x y ↔ ((assembly m glue L).map f).val.move x = y := Iff.rfl

/-- All identity slots, including negative slots between different layers. -/
theorem point_id (X : LocalRecord.{u,v} m glue L) (x y : Point X.realize.names) :
    (pointGraph (𝟙 X)).graph () x y ↔ x = y := by
  rw [point_slot]
  rw [(assembly m glue L).map_id X]
  exact iff_of_eq (congrArg (· = y) (Components.move_identity X.realize x))

/-- Equation (22.1) on all layers at once. The intermediate value includes its new indices. -/
theorem point_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Point X.realize.names)
    (z : Point Z.realize.names) :
    (pointGraph (f ≫ g)).graph () x z ↔
      ∃ y, (pointGraph f).graph () x y ∧ (pointGraph g).graph () y z := by
  simp only [point_slot, Functor.map_comp]
  have e := Components.move_comp ((assembly m glue L).map f).val
    ((assembly m glue L).map g).val x
  constructor
  · exact fun h => ⟨_, rfl, e.symm.trans h⟩
  · rintro ⟨_, rfl, h⟩
    exact e.trans h

end LocalRecord

end SHIGURE.Reconstruction.Geometry
