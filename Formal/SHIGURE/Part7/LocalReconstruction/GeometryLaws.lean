import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows

/-! # Laws, detectors, quantities and signatures (Example 22.2b)

## Implementation notes

The declarations may vary with the law, quantity or axis. A term and a
detector are names in the declared syntax. Their complete evaluation and
detection tables are supplied separately. In particular a table of tests
at selected inputs is not a replacement for a term or its evaluation.
Both functional and predicate quantities are included. Their indices can
be chosen independently, including either empty type.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- Primitive declarations of the third layer. -/
structure LawTypes where
  /-- Law names. -/
  Index : Type u
  /-- Inputs at the specified law. -/
  Input : Index → Type u
  /-- Terms whose values can be compared at that law. -/
  Term : Index → Type u
  /-- Common type of the two sides at that law. -/
  Result : Index → Type u
  /-- Detector labels, for instance finite circuit codes. -/
  Detector : Index → Type u
  /-- Functional quantities. -/
  Quantity : Type u
  /-- Type of each functional quantity. -/
  Value : Quantity → Type u
  /-- Predicate quantities. -/
  Predicate : Type u
  /-- The axes of the signature. -/
  Axis : Type u
  /-- A type of coordinates at each axis. -/
  Coordinate : Axis → Type u

/-- Independent law entries, including the detector at every law. -/
structure Equations (L : LawTypes.{u}) where
  /-- The two terms. -/
  sides : ∀ i, L.Term i × L.Term i
  /-- Designated inputs for the equation. -/
  specified : ∀ i, L.Input i → Prop
  /-- Term evaluation, including evaluations outside the designated inputs. -/
  eval : ∀ i, L.Term i → L.Input i → L.Result i
  /-- Designated detector. -/
  detector : ∀ i, L.Detector i
  /-- Detection at the indicated input. -/
  detects : ∀ i, L.Detector i → L.Input i → Prop

namespace Equations

variable {L : LawTypes.{u}}

/-- Every selected input must satisfy the equality of the two actual terms. -/
def Valid (e : Equations L) : Prop :=
  ∀ i x, e.specified i x → e.eval i (e.sides i).1 x = e.eval i (e.sides i).2 x

/-- The input and result types in an evaluation row depend on the law. -/
def evaluations (L : LawTypes.{u}) : Rows (∀ i, L.Term i → L.Input i → L.Result i) :=
  (Rows.graphs (fun i => L.Term i × L.Input i) L.Result).pack
    { toFun := fun g i t x => g i (t, x)
      invFun := fun f i q => f i q.1 q.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Tables of terms, input membership, evaluation and detection. -/
def entries (L : LawTypes.{u}) : Rows (Equations L) :=
  ((Rows.entries fun i => L.Term i × L.Term i).pair
    ((Rows.family fun i => Rows.entries fun _ : L.Input i => Prop).pair
      ((evaluations L).pair ((Rows.entries L.Detector).pair
        (Rows.family fun i => Rows.entries fun _ : L.Detector i × L.Input i => Prop))))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1,
        fun i d x => p.2.2.2.2 i (d, x)⟩
      invFun := fun e => (e.sides, e.specified, e.eval, e.detector, fun i q => e.detects i q.1 q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reconstruction after the pointwise equality test. -/
def rows (L : LawTypes.{u}) : Rows {e : Equations L // e.Valid} :=
  (entries L).check Valid

/-- The equality test uses the unique outputs of the two term graphs. -/
theorem valid_iff (t : (entries L).Data) :
    ((entries L).assemble t).Valid ↔
    ∀ i x, (t.2.1 i).value x →
      t.2.2.1.apply i ((t.1.value i).1, x) = t.2.2.1.apply i ((t.1.value i).2, x) := Iff.rfl

end Equations

/-- The object-dependent readings of quantities and signature coordinates. -/
structure Quantities (O : Type u) (L : LawTypes.{u}) where
  /-- Functional invariant values. -/
  value : ∀ q, O → L.Value q
  /-- Predicate invariant values. -/
  predicate : L.Predicate → O → Prop
  /-- Selection of axes. -/
  selected : L.Axis → Prop
  /-- The signature coordinate at each structure object. -/
  coordinate : ∀ i, O → L.Coordinate i

/-- Only point values, membership bits and function graphs occur on the local side. -/
def Quantities.rows (O : Type u) (L : LawTypes.{u}) : Rows (Quantities O L) :=
  ((Rows.graphs (fun _ => O) L.Value).pair
    ((Rows.entries fun _ : L.Predicate × O => Prop).pair
      ((Rows.entries fun _ : L.Axis => Prop).pair
        (Rows.graphs (fun _ => O) L.Coordinate)))).pack
    { toFun := fun p => ⟨p.1, fun i x => p.2.1 (i, x), p.2.2.1, p.2.2.2⟩
      invFun := fun q => (q.value, (fun p => q.predicate p.1 p.2), q.selected, q.coordinate)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SHIGURE.Reconstruction.Geometry
