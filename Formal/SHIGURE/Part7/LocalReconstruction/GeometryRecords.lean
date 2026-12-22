import Formal.SHIGURE.Part7.LocalReconstruction.GeometryDeclarations
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBase
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContext
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGluing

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
  /-- Invariants and signature. -/
  quantities : Quantities D.Object D.law
  /-- The context operations, observable rings and readouts. -/
  context : Context D.Reading D.Arrow D.Obs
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

/-- Complete list of the tests on the collected lower-level answers. -/
structure Valid (a : Entries D) (glue : Bool) : Prop where
  /-- Finiteness of the recovered selected family and its extraction equation. -/
  base : a.base.Valid
  /-- Support, composition and action laws. -/
  operations : a.operations.Valid
  /-- All designated inputs satisfy the law tests. -/
  equations : a.equations.Valid
  /-- Category, readout and observable restriction equations. -/
  context : a.context.Valid
  /-- The designated covers meet their stated conditions. -/
  coverage : a.coverage.Valid a.context.compose
  /-- Substitution and stability on raw relation generators. -/
  raw : letI := a.ring
        a.raw.Valid a.context.compose
  /-- Extension from matching pieces whenever the presentation requires it. -/
  gluing : letI := a.ring
           glue = true → ∀ d, a.coverage.chosen d → a.raw.Extends raw d
  /-- The three actions and their reading conditions. -/
  realization : a.realization.Valid a.context.compose a.base.member

/-- The polynomial table type depends on the ring actually recovered at the previous stage. -/
def polynomialRows (D : Declarations.{u,v} L) :
    Rows (Σ r : CommRing D.Coeff, @Raw L D.Ctx D.Arrow D.chart D.Coeff r) :=
  (RingData.rows D.Coeff).next fun r => @Raw.entries L D.Ctx D.Arrow D.chart D.Coeff r

/-- Each component of this product comes from its independent primitive rows. -/
def rows (D : Declarations.{u,v} L) : Rows (Entries D) :=
  let core := ((Base.entries D.Source D.Atom).pair (Operations.entries D.Atom D.Op)).pair
    ((Equations.entries D.law).pair (Quantities.rows D.Object D.law))
  let site := (Context.entries D.Reading D.Arrow D.Obs).pair (Coverage.entries D.Need D.Arrow)
  (core.pair (site.pair ((polynomialRows D).pair
    (Realization.entries D.Atom D.Arrow D.real)))).pack
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2,
        p.2.2.1.1, p.2.2.1.2, p.2.2.2⟩
      invFun := fun a => (((a.base, a.operations), (a.equations, a.quantities)),
        (a.context, a.coverage), ⟨a.ring, a.raw⟩, a.realization)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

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
  X.data.operations.form (Base.selected ⟨X.data.base, X.valid.base⟩)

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
