import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRecords
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBaseMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySensorMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChartMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRealizationMaps

/-! # All comparisons of complete records (Example 22.2b)

## Implementation notes

`Components` contains only typed functions and the required inverse
components, with no preservation test. In its local format the output
of a context graph determines the actual raw and realization graph types.
`Valid` performs the six groups of preservation checks on the primitive
outputs. The invariant identifications occur solely as existence tests.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {m : Mode} {glue : Bool} {L : Type u}

/-- All comparison components, before imposing any cross-layer preservation equations. -/
structure Components (X Y : Record.{u,v} m glue L) where
  /-- Pointed source, Atom and structure maps. -/
  base : BaseMap X.names.Source X.names.Atom X.names.Op Y.names.Source Y.names.Atom Y.names.Op
  /-- Law and signature correspondences. -/
  law : LawMap X.names.law Y.names.law
  /-- Context maps with their observable isomorphisms. -/
  context : ContextMap X.data.context Y.data.context
  /-- Directed coefficient map and the raw links of the chosen mode. -/
  raw : letI := X.data.ring
        letI := Y.data.ring
        RawMap m context.arrows X.names.chart Y.names.chart X.names.Coeff Y.names.Coeff
  /-- Directed or invertible realization components at the corresponding contexts. -/
  realization : RealMap m context.arrows.obj X.names.real Y.names.real

namespace Components

variable {X Y Z W : Record.{u,v} m glue L}

/-- Recover the context comparison before the two graph families that depend on it. -/
def rows (X Y : Record.{u,v} m glue L) : Rows (Components X Y) := by
  letI := X.data.ring
  letI := Y.data.ring
  let first := (BaseMap.rows X.names.Source X.names.Atom X.names.Op
    Y.names.Source Y.names.Atom Y.names.Op).pair (LawMap.rows X.names.law Y.names.law)
  let other := (ContextMap.rows X.data.context Y.data.context).next
    (V := fun c => RawMap m c.arrows X.names.chart Y.names.chart X.names.Coeff Y.names.Coeff ×
      RealMap m c.arrows.obj X.names.real Y.names.real)
    (fun c => (RawMap.rows m c.arrows X.names.chart Y.names.chart X.names.Coeff Y.names.Coeff).pair
      (RealMap.rows m c.arrows.obj X.names.real Y.names.real))
  exact (first.pair other).pack
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun a => ((a.base, a.law), ⟨a.context, a.raw, a.realization⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reindex the two kinds of observable values by the same lower-level maps. -/
def reading (a : Components X Y) : X.names.Reading → Y.names.Reading
  | .symbolic i x => .symbolic (a.law.index i) (a.base.atom x)
  | .residual o i x => .residual (a.base.objects.obj o) (a.law.index i) (a.base.atom x)

/-- Every coverage role retains the underlying Atom, law, axis or context correspondence. -/
def need (a : Components X Y) : X.names.Need → Y.names.Need
  | .support x => .support (a.base.atom x)
  | .equation i x => .equation (a.law.index i) (a.base.atom x)
  | .witness i x => .witness (a.law.index i) (a.base.atom x)
  | .axis i => .axis (a.law.axis i)
  | .context i => .context (a.context.arrows.obj i)

/-- Exactly the tests on the independent outputs of the two records and of their comparison. -/
structure Valid (a : Components X Y) : Prop where
  /-- The source and object comparisons satisfy the first two layers. -/
  base : a.base.Preserves X.data.base X.data.operations Y.data.base Y.data.operations
  /-- All law tests, including existence of invariant identifications. -/
  law : a.law.Preserves a.base.objects.obj X.data.equations X.data.quantities
    Y.data.equations Y.data.quantities
  /-- The same Atom and label maps transport the detector syntax and probes. -/
  sensors : X.data.sensors.Preserves Y.data.sensors a.base.atom a.law
  /-- The context functor and observable squares. -/
  context : a.context.Preserves a.reading
  /-- The same functor compares every designated cover and all overlaps. -/
  coverage : X.data.coverage.Preserves Y.data.coverage a.context.arrows a.need
  /-- The label, relation and restriction tests on free polynomials. -/
  raw : letI := X.data.ring
        letI := Y.data.ring
        a.raw.Preserves X.data.raw Y.data.raw
  /-- Both the readings and all the actual context actions are preserved. -/
  realization : RealMap.Preserves (f := a.context.arrows) a.realization
    X.data.realization Y.data.realization a.base.atom

/-- The component identities. -/
def identity (X : Record.{u,v} m glue L) : Components X X := by
  letI := X.data.ring
  exact ⟨BaseMap.identity _ _ _, LawMap.identity _, ContextMap.identity _,
    RawMap.identity m _ _ _, RealMap.identity _ _⟩

/-- Ordinary composition of every forward component and reverse composition of every inverse. -/
def comp (a : Components X Y) (b : Components Y Z) : Components X Z := by
  letI := X.data.ring
  letI := Y.data.ring
  letI := Z.data.ring
  exact ⟨a.base.comp b.base, a.law.comp b.law, a.context.comp b.context,
    a.raw.comp b.raw, a.realization.comp b.realization⟩

/-- The identity satisfies every preservation equation, in both conventions. -/
theorem valid_id (X : Record.{u,v} m glue L) : (identity X).Valid := by
  letI := X.data.ring
  refine ⟨BaseMap.preserves_id _ _, LawMap.preserves_id _ _, Sensors.preserves_id _, ?_, ?_,
    RawMap.preserves_id m _, RealMap.preserves_id m _⟩
  · rw [show (identity X).reading = id by funext x; cases x <;> rfl]
    exact ContextMap.preserves_id _
  · rw [show (identity X).need = id by funext x; cases x <;> rfl]
    exact Coverage.preserves_id _

/-- The componentwise composite passes every test. -/
theorem Valid.comp {a : Components X Y} {b : Components Y Z} (h : a.Valid) (k : b.Valid) :
    (a.comp b).Valid := by
  letI := X.data.ring
  letI := Y.data.ring
  letI := Z.data.ring
  refine ⟨h.base.comp k.base, h.law.comp k.law, h.sensors.comp k.sensors, ?_, ?_,
    h.raw.comp k.raw, h.realization.comp k.realization⟩
  · rw [show (a.comp b).reading = b.reading ∘ a.reading by funext x; cases x <;> rfl]
    exact h.context.comp k.context
  · rw [show (a.comp b).need = b.need ∘ a.need by funext x; cases x <;> rfl]
    exact h.coverage.comp k.coverage

/-- Acceptance and matching at an actual object can both be tested after transport,
including when the object map is noninjective. -/
theorem Valid.observation_iff {a : Components X Y} (h : a.Valid) (o : X.names.Object)
    (i : X.names.law.Index) (d : Circuit.Datum X.names.Atom) :
    (Circuit.Matches (Circuit.move a.base.atom d)
        (Y.data.operations.formation.config (a.base.objects.obj o)) ∧
      Y.data.sensors.answers (a.law.index i) (Y.data.equations.detector (a.law.index i))
        (Circuit.move a.base.atom d)) ↔
      Circuit.Matches d (X.data.operations.formation.config o) ∧
        X.data.sensors.answers i (X.data.equations.detector i) d :=
  h.sensors.observation_iff X.valid.sensors Y.valid.sensors i (h.law.detector i)
    (h.base.config o) d

/-- Left unit on all components, with their actual dependent types. -/
theorem id_comp (a : Components X Y) : (identity X).comp a = a := by cases m <;> rfl

/-- Right unit in either convention. -/
theorem comp_id (a : Components X Y) : a.comp (identity Y) = a := by cases m <;> rfl

/-- All forward and inverse components associate. -/
theorem assoc (a : Components X Y) (b : Components Y Z) (c : Components Z W) :
    (a.comp b).comp c = a.comp (b.comp c) := by cases m <;> rfl

end Components

/-- The full category of comparisons of the selected convention, including noninvertible maps. -/
instance Components.recordCategory : Category.{max u v} (Record.{u,v} m glue L) where
  Hom X Y := {a : Components X Y // a.Valid}
  id X := ⟨Components.identity X, Components.valid_id X⟩
  comp a b := ⟨a.val.comp b.val, a.property.comp b.property⟩
  id_comp a := Subtype.ext (Components.id_comp a.val)
  comp_id a := Subtype.ext (Components.comp_id a.val)
  assoc a b c := Subtype.ext (Components.assoc a.val b.val c.val)

end SHIGURE.Reconstruction.Geometry
