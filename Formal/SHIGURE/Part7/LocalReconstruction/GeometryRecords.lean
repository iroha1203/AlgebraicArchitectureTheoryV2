import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRoleQueries
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextFields
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBase
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContext
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGluing
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryIntersections
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySensorRows

/-! # The six layers of a complete geometry record (Example 22.2b)

## Implementation notes

`Entries` lists the recovered primitive values without the object tests.
The local type `Entries.rows` is built solely from the independent blocks
of finite queries. The coefficient and observable ring operations are
read before the polynomials and the restriction graphs. The object tests
are then imposed on these primitive outputs by `Rows.check`. This yields
both directions of the object reconstruction, including assembly from
arbitrary checked answers.

The mode tags distinguish the two categories with the same objects.
For an optional presentation in which the root itself represents glued
sections one can additionally require the unique extension test. The
matching-family ring and the two- and three-fold agreement theorems are
available without that additional requirement.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- All primitive fields after interpreting their type declarations. -/
structure Entries {L : Type u} (D : Declarations.{u,v} L) where
  /-- The pointed source and Atom predicates. -/
  base : Base D.Source D.Atom
  /-- Object formation, operations and actions. -/
  operations : Operations D.Atom D.Op
  /-- Terms, evaluation, inputs and detectors. -/
  equations : Equations D.law
  /-- Syntax and probe answers on signed observations. -/
  sensors : Sensors D.Atom D.law
  /-- Invariants and signature. -/
  quantities : Quantities D.Object D.law
  /-- The context operations, observable rings and readouts. -/
  context : Context D.Reading D.Arrow D.Obs
  /-- The additional type and point of every context, independent of its realization. -/
  extension : D.Ctx → Selection.{u}
  /-- Required and visible readings and designated overlap diagrams. -/
  coverage : Coverage D.Need D.Arrow
  /-- The coefficient ring. -/
  ring : CommRing D.Coeff
  /-- Raw relations and restriction polynomials over these coefficients. -/
  raw : @Raw L D.Ctx D.Arrow D.chart D.Coeff ring
  /-- The actual support, axis and observable actions. -/
  realization : Realization D.Atom D.Arrow D.real

namespace Entries

variable {L : Type u} {D : Declarations.{u,v} L}

/-- The original primitive context, built from separate carrier, point and predicate rows. -/
def fields (a : Entries D) (c : D.Ctx) : ContextFields D.Atom :=
  ⟨D.real.Support c, D.real.Axis c, D.real.Observable c,
    a.realization.supports c, a.realization.axes c, a.realization.observables c, a.extension c⟩

/-- Every extension query is answered from the independent pair of type and point. -/
theorem extension_iff (a : Entries D) (c : D.Ctx) (w : Selection.{u}) :
    (a.fields c).answer (.extension w.Carrier w.value) ↔ w = a.extension c :=
  (a.fields c).extension_iff w

/-- A failure has a witness among the actual context and Atom coordinates.
This predicate has no independent local bit. -/
def Fails (a : Entries D) (o : D.Object) (i : D.law.Index) : Prop :=
  ∃ c x, a.context.read c (.residual o i x) ≠ (letI := a.context.ring c; (0 : D.Obs c))

/-- Having a nonzero coordinate is exactly the negation of simultaneous vanishing. -/
theorem fails_iff (a : Entries D) (o : D.Object) (i : D.law.Index) :
    a.Fails o i ↔
      ¬ ∀ c x, a.context.read c (.residual o i x) = (letI := a.context.ring c; (0 : D.Obs c)) := by
  simp only [Fails, not_forall]

/-- Complete list of the tests on the collected lower-level answers. -/
structure Valid (a : Entries D) (glue : Bool) : Prop where
  /-- Finiteness of the recovered selected family and its extraction equation. -/
  base : a.base.Valid
  /-- Support, composition and action laws. -/
  operations : a.operations.Valid
  /-- All designated inputs satisfy the law tests. -/
  equations : a.equations.Valid
  /-- Syntax and observed responses agree. -/
  sensors : a.sensors.Valid a.equations
  /-- Every accepted matching datum refutes the actual residual equations. -/
  sound : a.sensors.Sound a.equations a.operations.formation.config a.Fails
  /-- Category, readout and observable restriction equations. -/
  context : a.context.Valid
  /-- The designated covers meet their stated conditions. -/
  coverage : a.coverage.Valid a.context.compose Declarations.Need.allowPair
    Declarations.Need.context
  /-- Both requirements and visibility retain exactly the declared coordinate domains,
  even for unrequired readings and for contexts outside the chosen covers. -/
  role : ∀ c, ByRole.Active a.equations (a.coverage.required c) ∧
    ByRole.Active a.equations (a.coverage.visible c)
  /-- Substitution and stability on raw relation generators. -/
  raw : letI := a.ring
        a.raw.Valid a.context.compose
  /-- Extension from matching pieces whenever the presentation requires it. -/
  gluing : letI := a.ring
           glue = true → ∀ d, a.coverage.chosen d → a.raw.Extends raw d
  /-- The three actions and their reading conditions. -/
  realization : a.realization.Valid a.context.compose a.base.member

/-- The role condition is exactly unique recovery of both sets of primitive fields
at every context. The two tables need not make the same choices. -/
theorem role_iff (a : Entries D) :
    (∀ c, ByRole.Active a.equations (a.coverage.required c) ∧
      ByRole.Active a.equations (a.coverage.visible c)) ↔
    ∀ c, (∃! p : ByRole D a.equations, p.read = a.coverage.required c) ∧
      ∃! p : ByRole D a.equations, p.read = a.coverage.visible c := by
  simp only [ByRole.active_iff]

/-- The polynomial table type depends on the ring actually recovered at the previous stage. -/
def polynomialRows (D : Declarations.{u,v} L) :
    Rows (Σ r : CommRing D.Coeff, @Raw L D.Ctx D.Arrow D.chart D.Coeff r) :=
  (RingData.rows D.Coeff).next fun r => @Raw.entries L D.Ctx D.Arrow D.chart D.Coeff r

/-- Each component of this product comes from its independent primitive rows. -/
def rows (D : Declarations.{u,v} L) : Rows (Entries D) :=
  let core := ((Base.entries D.Source D.Atom).pair (Operations.entries D.Atom D.Op)).pair
    ((Equations.entries D.law).pair ((Sensors.rows D.Atom D.law).pair
      (Quantities.rows D.Object D.law)))
  let site := (Context.entries D.Reading D.Arrow D.Obs).pair
    ((Rows.family fun _ : D.Ctx => Selection.rows.{u}).pair (Coverage.separated D.Need D.Arrow))
  (core.pair (site.pair ((polynomialRows D).pair
    (Realization.entries D.Atom D.Arrow D.real)))).pack
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1.1,
        p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2⟩
      invFun := fun a => (((a.base, a.operations), (a.equations, a.sensors, a.quantities)),
        (a.context, a.extension, a.coverage), ⟨a.ring, a.raw⟩, a.realization)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- At any candidate context the recovered value is the one supplied by the
corresponding extension tables, independent of every other field. -/
theorem extension_slot (t : (rows D).Data) (c : D.Ctx) :
    ((rows D).assemble t).extension c = Selection.rows.assemble (t.2.1.2.1 c) := rfl

/-- The support test on a recovered context uses the actual selected family. -/
theorem Valid.support {a : Entries D} {glue : Bool} (h : a.Valid glue)
    (c : D.Ctx) (x : (a.fields c).Support) (b : D.Atom)
    (p : (a.fields c).supports x b) : a.base.member b :=
  h.realization.selected c x b p

end Entries

/-- Semantic records. The first parameter selects the morphisms of this category. -/
structure Record (m : Mode) (glue : Bool) (L : Type u) where
  /-- All carrier names, with no finiteness bound. -/
  names : Declarations.{u,v} L
  /-- All primitive values. -/
  data : Entries names
  /-- The object conditions. -/
  valid : data.Valid glue

namespace Record

variable {m : Mode} {glue : Bool} {L : Type u}

/-- Reconstruction in dependency order, using the tests on the primitive values. -/
def rows (m : Mode) (glue : Bool) (L : Type u) : Rows (Record.{u,v} m glue L) :=
  ((Declarations.rows.{u,v} L).next
    (V := fun D => {a : Entries D // a.Valid glue})
    (fun D => (Entries.rows D).check fun a => a.Valid glue)).pack
    { toFun := fun p => ⟨p.1, p.2.val, p.2.property⟩
      invFun := fun X => ⟨X.names, X.data, X.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Selected structure object obtained from the actual recovered finite family. -/
def selected (X : Record.{u,v} m glue L) : X.names.Object :=
  X.data.operations.generated (Base.selected ⟨X.data.base, X.valid.base⟩)

/-- Formation retains all three inputs computed from the selected family. -/
theorem selected_config (X : Record.{u,v} m glue L) :
    X.data.operations.formation.config X.selected =
      X.data.operations.configuration (Base.selected ⟨X.data.base, X.valid.base⟩) :=
  X.valid.operations.generated_config _

/-- The actual generated object has exactly the recovered finite family. -/
theorem selected_member_iff (X : Record.{u,v} m glue L) (a : X.names.Atom) :
    (X.data.operations.formation.config X.selected).member a ↔ X.data.base.member a := by
  rw [selected_config, (X.data.operations.configuration_entries _).1]
  exact Base.mem_selected_iff _ _

/-- A transported support along any specified inclusion can read only Atoms
of the generated object. No extra choice of support witness enters a cover. -/
theorem non_generating (X : Record.{u,v} m glue L) (p : Cover X.names.Arrow)
    (i : p.Index) (z : X.names.real.Support (p.piece i)) (a : X.names.Atom)
    (ha : X.data.realization.supports p.root (X.data.realization.push (p.inclusion i) z) a) :
    (X.data.operations.formation.config X.selected).member a :=
  (X.selected_member_iff a).mpr (X.valid.realization.selected _ _ _ ha)

/-- Acceptance of a matching list yields a nonzero actual residual.
This applies even to lists not used as input annotations. -/
theorem residual (X : Record.{u,v} m glue L) (o : X.names.Object)
    (i : X.names.law.Index) (d : Circuit.Datum X.names.Atom)
    (h : Circuit.Matches d (X.data.operations.formation.config o))
    (p : X.data.sensors.answers i (X.data.equations.detector i) d) :
    ∃ c x, X.data.context.read c (.residual o i x) ≠
      (letI := X.data.context.ring c; (0 : X.names.Obs c)) :=
  (X.valid.sensors.sound_iff _ _).mp X.valid.sound i o d h p

/-- Every selected cover has pairwise agreement for all sections. -/
theorem agrees (X : Record.{u,v} m glue L) (d : Cover X.names.Arrow)
    (hd : X.data.coverage.chosen d) :
    letI := X.data.ring
    ∀ x : X.data.raw.Sections d.root, X.data.raw.Matches X.valid.raw d
      (fun i => X.data.raw.restrict X.valid.raw (d.inclusion i) x) := by
  letI := X.data.ring
  exact X.data.raw.pair X.valid.raw d (X.valid.coverage d hd).1

/-- In the gluing convention the recovered root and matching-family rings are isomorphic. -/
def glueIso (X : Record.{u,v} m true L) (d : Cover X.names.Arrow)
    (hd : X.data.coverage.chosen d) :
    letI := X.data.ring
    X.data.raw.Sections d.root ≃+* X.data.raw.glued X.valid.raw d := by
  letI := X.data.ring
  exact X.data.raw.glueIso X.valid.raw d (X.valid.coverage d hd).1 (X.valid.gluing rfl d hd)

end Record

end SHIGURE.Reconstruction.Geometry
