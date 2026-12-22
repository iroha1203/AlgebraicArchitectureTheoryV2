import Formal.SHIGURE.Part7.LocalReconstruction.GeometryDeclarations

/-! # The domain of equation-coordinate queries (Example 22.2b)

## Implementation notes

A query for an equation coordinate names a required law. A witness can
name any law. We present each requirement or visibility row in two ways.
The typed fields use a subtype of law indices. A common table on all
names instead gives the unique false response on every inactive coordinate.
Both presentations retain the independent context reading. The same
conversion applies to each row, even away from the designated covers.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

variable {L : Type u} {D : Declarations.{u,v} L}

/-- A single row on the actual carriers of the five coverage roles. -/
@[ext]
structure ByRole (D : Declarations.{u,v} L) (e : Equations D.law) where
  /-- Atom support. -/
  support : D.Atom → Prop
  /-- Only laws declared required supply equation coordinates. -/
  equation : {i : D.law.Index // e.role i = .required} → D.Atom → Prop
  /-- Witnesses use the entire index type. -/
  witness : D.law.Index → D.Atom → Prop
  /-- An independent axis reading. -/
  axis : D.law.Axis → Prop
  /-- A context reading, in particular visibility of the root. -/
  context : D.Ctx → Prop

namespace ByRole

variable {e : Equations D.law}

/-- In a table indexed by all candidate names, a positive equation
answer must have the required role. Other readings are unrestricted. -/
def Active (e : Equations D.law) (p : D.Need → Prop) : Prop :=
  ∀ i x, p (.equation i x) → e.role i = .required

/-- Read a row on all names, filling inactive coordinates by false. -/
def read (r : ByRole D e) : D.Need → Prop
  | .support x => r.support x
  | .equation i x => ∃ h, r.equation ⟨i, h⟩ x
  | .witness i x => r.witness i x
  | .axis i => r.axis i
  | .context c => r.context c

/-- The domain check is necessary on every row, with no cover hypothesis. -/
theorem active_read (r : ByRole D e) : Active e r.read :=
  fun _ _ h => h.choose

/-- Retrieve exactly the original required-coordinate bit. -/
theorem read_equation (r : ByRole D e) (i : D.law.Index) (h : e.role i = .required)
    (x : D.Atom) : r.read (.equation i x) ↔ r.equation ⟨i, h⟩ x :=
  ⟨fun p => p.choose_spec, fun b => ⟨h, b⟩⟩

/-- Restrict the candidate row to the five original domains. -/
def restrict (e : Equations D.law) (p : D.Need → Prop) : ByRole D e :=
  ⟨fun x => p (.support x), fun i x => p (.equation i.val x), fun i x => p (.witness i x),
    fun i => p (.axis i), fun c => p (.context c)⟩

/-- A typed row loses no values under extension and restriction. -/
theorem restrict_read (r : ByRole D e) : restrict e r.read = r := by
  apply ByRole.ext
  · rfl
  · funext i x
    exact propext (read_equation r i.1 i.2 x)
  · rfl
  · rfl
  · rfl

/-- The domain test is also sufficient to recover every original answer.
In particular it is necessary even for visibility without a requirement. -/
theorem read_restrict_iff (e : Equations D.law) (p : D.Need → Prop) :
    (restrict e p).read = p ↔ Active e p := by
  constructor
  · intro h
    exact h ▸ active_read (restrict e p)
  · intro h
    funext n
    cases n with
    | equation i x =>
      exact propext ⟨fun b => b.choose_spec, fun b => ⟨h i x b, b⟩⟩
    | _ => rfl

/-- All and only the original typed fields correspond to checked rows. -/
def equiv (D : Declarations.{u,v} L) (e : Equations D.law) :
    ByRole D e ≃ {p : D.Need → Prop // Active e p} where
  toFun r := ⟨r.read, r.active_read⟩
  invFun p := restrict e p.val
  left_inv r := r.restrict_read
  right_inv p := Subtype.ext ((read_restrict_iff _ _).mpr p.property)

/-- There is a unique typed row representing a candidate table exactly
when that table contains no positive answer outside its declared domain. -/
theorem active_iff (e : Equations D.law) (p : D.Need → Prop) :
    Active e p ↔ ∃! r : ByRole D e, r.read = p := by
  constructor
  · intro h
    refine ⟨restrict e p, (read_restrict_iff e p).mpr h, ?_⟩
    intro r hr
    rw [← hr, restrict_read]
  · rintro ⟨r, rfl, _⟩
    exact r.active_read

end ByRole

end SHIGURE.Reconstruction.Geometry
