import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLaws
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRealization

/-! # Recovering the type declarations of a complete geometry record (Example 22.2b)

## Implementation notes

Types are read just like other primitive names, one at a time. The type
of a later query is formed using the corresponding earlier singleton
output. In particular the local side has no family of completed contexts
or rings. Variable-dependent local data and the fibers of every hom-set
are queried separately. Coefficients can live in a separate universe.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- One type name and a dependent type name for every one of its elements. -/
def typedFamily : Rows (Σ I : Type u, I → Type u) :=
  (Rows.point (Type u)).next fun I => Rows.entries fun _ : I => Type u

/-- Type declarations for laws including the four dependent families. -/
def LawTypes.rows : Rows LawTypes.{u} :=
  let laws := (Rows.point (Type u)).next
    (V := fun I => (I → Type u) × (I → Type u) × (I → Type u) × (I → Type u))
    (fun I =>
      let t := Rows.entries fun _ : I => Type u
      t.pair (t.pair (t.pair t)))
  (laws.pair (typedFamily.pair ((Rows.point (Type u)).pair typedFamily))).pack
    { toFun := fun t =>
        ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2,
          t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      invFun := fun L =>
        (⟨L.Index, L.Input, L.Term, L.Result, L.Detector⟩, ⟨L.Quantity, L.Value⟩,
          L.Predicate, ⟨L.Axis, L.Coordinate⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Independently typed operation or arrow names on every ordered pair. -/
def homTypes (C : Type u) : Rows (C → C → Type u) :=
  (Rows.entries fun _ : C × C => Type u).pack
    { toFun := fun p x y => p (x, y)
      invFun := fun p q => p q.1 q.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The names of all primitive types of the six layers. -/
structure Declarations (L : Type u) where
  /-- Source carrier. -/
  Source : Type u
  /-- Atom carrier, independently of the source carrier. -/
  Atom : Type u
  /-- Structure objects. -/
  Object : Type u
  /-- Operations indexed by source and target. -/
  Op : Object → Object → Type u
  /-- Law, quantity and signature names. -/
  law : LawTypes.{u}
  /-- Context names. -/
  Ctx : Type u
  /-- All actual context arrow names. -/
  Arrow : Ctx → Ctx → Type u
  /-- The observable carrier at each context. -/
  Obs : Ctx → Type u
  /-- The coefficient carrier. -/
  Coeff : Type v
  /-- Coordinate and local-data declarations. -/
  chart : Ctx → Names L
  /-- Actual realization carriers. -/
  real : RealTypes Ctx

namespace Declarations

variable {L : Type u}

/-- All context names, including the dependent chart and realization declarations. -/
def contextRows (L : Type u) :
    Rows (Σ C : Type u, (C → C → Type u) × (C → Type u) × (C → Names L) × RealTypes C) :=
  (Rows.point (Type u)).next fun C =>
    (homTypes C).pair ((Rows.entries fun _ : C => Type u).pair
      ((Rows.family fun _ : C => Names.rows L).pair (RealTypes.rows C)))

/-- The entire dependent type declaration is recovered from the individual named entries. -/
def rows (L : Type u) : Rows (Declarations.{u,v} L) :=
  let t := Rows.point (Type u)
  let ops := t.next (V := fun I => I → I → Type u) homTypes
  ((t.pair t).pair ((ops.pair LawTypes.rows).pair
    ((contextRows L).pair (Rows.point (Type v))))).pack
    { toFun := fun p =>
        ⟨p.1.1, p.1.2, p.2.1.1.1, p.2.1.1.2, p.2.1.2, p.2.2.1.1,
          p.2.2.1.2.1, p.2.2.1.2.2.1, p.2.2.2, p.2.2.1.2.2.2.1, p.2.2.1.2.2.2.2⟩
      invFun := fun a => ((a.Source, a.Atom), (⟨a.Object, a.Op⟩, a.law),
        ⟨a.Ctx, a.Arrow, a.Obs, a.chart, a.real⟩, a.Coeff)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Symbolic and object-dependent readouts at every law and Atom. -/
inductive Reading (a : Declarations.{u,v} L) : Type u
  /-- Symbolic coordinate. -/
  | symbolic (i : a.law.Index) (x : a.Atom)
  /-- Residual at a structure object. -/
  | residual (o : a.Object) (i : a.law.Index) (x : a.Atom)

/-- All roles needed in the coverage queries, with their actual primitive types. -/
inductive Need (a : Declarations.{u,v} L) : Type u
  /-- Coverage of support. -/
  | support (x : a.Atom)
  /-- Coverage of an equation coordinate. -/
  | equation (i : a.law.Index) (x : a.Atom)
  /-- Coverage of a selected symbolic witness. -/
  | witness (i : a.law.Index) (x : a.Atom)
  /-- Readability of a signature axis. -/
  | axis (i : a.law.Axis)
  /-- Visibility of a context. -/
  | context (i : a.Ctx)

/-- Only equation coordinates and symbolic witnesses can be discharged on an overlap. -/
def Need.allowPair {a : Declarations.{u,v} L} : a.Need → Prop
  | .equation _ _ | .witness _ _ => True
  | .support _ | .axis _ | .context _ => False

/-- The role test is completely determined by the name of the primitive requirement. -/
theorem Need.allowPair_iff {a : Declarations.{u,v} L} (n : a.Need) :
    n.allowPair ↔ ∃ i x, n = .equation i x ∨ n = .witness i x := by
  cases n with
  | equation i x => exact iff_of_true trivial ⟨i, x, Or.inl rfl⟩
  | witness i x => exact iff_of_true trivial ⟨i, x, Or.inr rfl⟩
  | _ => simp [allowPair]

end Declarations

end SHIGURE.Reconstruction.Geometry
