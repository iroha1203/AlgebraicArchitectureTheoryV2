import Formal.SHIGURE.Part7.LocalReconstruction.GeometryConfigurations

/-! # Reading all primitive fields at a context (Example 22.2b)

## Implementation notes

The support, axis and observable types are independent of the type of
an extension. Two contexts can have identical minimal data and differ
only at the selected extension value. A response concerns one carrier,
one extension entry or one predicate at one typed point. Testing a point
at a different carrier always gives the unique negative answer.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- The realized data at one context, including its independently chosen extension. -/
structure ContextFields (A : Type u) where
  /-- Local support names. -/
  Support : Type u
  /-- Local axis names. -/
  Axis : Type u
  /-- Local observable names, separate from the ring of observables. -/
  Observable : Type u
  /-- A support reading at a single Atom. -/
  supports : Support → A → Prop
  /-- Readable axes. -/
  axes : Axis → Prop
  /-- Readable observables. -/
  observables : Observable → Prop
  /-- A type and a selected value, both independent of the minimal fields. -/
  extension : Selection.{u}

namespace ContextFields

/-- A primitive question, typed before the carriers of a candidate have been recovered. -/
inductive Query (A : Type u)
  /-- The support type. -/
  | supportType (T : Type u)
  /-- The axis type. -/
  | axisType (T : Type u)
  /-- The observable type. -/
  | observableType (T : Type u)
  /-- Test a proposed extension type and point. -/
  | extension (T : Type u) (x : T)
  /-- Test support at an Atom. -/
  | support (T : Type u) (x : T) (a : A)
  /-- Test axis membership. -/
  | axis (T : Type u) (x : T)
  /-- Test observable membership. -/
  | observable (T : Type u) (x : T)

variable {A : Type u}

/-- The bit returned for a single role or point. -/
def answer (c : ContextFields A) : Query A → Prop
  | .supportType T => T = c.Support
  | .axisType T => T = c.Axis
  | .observableType T => T = c.Observable
  | .extension T x => (⟨T, x⟩ : Selection) = c.extension
  | .support T x a => ∃ h : T = c.Support, c.supports (h ▸ x) a
  | .axis T x => ∃ h : T = c.Axis, c.axes (h ▸ x)
  | .observable T x => ∃ h : T = c.Observable, c.observables (h ▸ x)

/-- A single probe separates any two different extension choices. -/
theorem extension_iff (c : ContextFields A) (w : Selection.{u}) :
    c.answer (.extension w.Carrier w.value) ↔ w = c.extension := Iff.rfl

/-- At the selected support type the answer is exactly the incidence bit. -/
theorem support_iff (c : ContextFields A) (x : c.Support) (a : A) :
    c.answer (.support c.Support x a) ↔ c.supports x a :=
  ⟨fun h => h.choose_spec, fun h => ⟨rfl, h⟩⟩

/-- At the selected axis type the answer is exactly the axis reading. -/
theorem axis_iff (c : ContextFields A) (x : c.Axis) :
    c.answer (.axis c.Axis x) ↔ c.axes x :=
  ⟨fun h => h.choose_spec, fun h => ⟨rfl, h⟩⟩

/-- At the selected observable type the answer is exactly the observable reading. -/
theorem observable_iff (c : ContextFields A) (x : c.Observable) :
    c.answer (.observable c.Observable x) ↔ c.observables x :=
  ⟨fun h => h.choose_spec, fun h => ⟨rfl, h⟩⟩

/-- Equality of all individual answers implies equality of all seven fields,
including the extension carrier and value. -/
theorem eq_iff (c d : ContextFields A) :
    c = d ↔ ∀ q, c.answer q ↔ d.answer q := by
  constructor
  · rintro rfl
    exact fun _ => Iff.rfl
  · intro h
    have hs : c.Support = d.Support := (h (.supportType c.Support)).mp rfl
    have ht : c.Axis = d.Axis := (h (.axisType c.Axis)).mp rfl
    have hu : c.Observable = d.Observable := (h (.observableType c.Observable)).mp rfl
    have he : c.extension = d.extension :=
      (h (.extension c.extension.Carrier c.extension.value)).mp rfl
    rcases c with ⟨S, T, U, s, t, u, w⟩
    rcases d with ⟨S', T', U', s', t', u', w'⟩
    change S = S' at hs
    change T = T' at ht
    change U = U' at hu
    change w = w' at he
    subst S' T' U' w'
    let v : ContextFields A := ⟨S, T, U, s, t, u, w⟩
    let v' : ContextFields A := ⟨S, T, U, s', t', u', w⟩
    have a : s = s' := by
      funext x i
      exact propext ((v.support_iff x i).symm.trans
        ((h (.support S x i)).trans (v'.support_iff x i)))
    have b : t = t' := by
      funext x
      exact propext ((v.axis_iff x).symm.trans ((h (.axis T x)).trans (v'.axis_iff x)))
    have g : u = u' := by
      funext x
      exact propext ((v.observable_iff x).symm.trans
        ((h (.observable U x)).trans (v'.observable_iff x)))
    rw [a, b, g]

/-- Rejection of a candidate always has a witness at one primitive query. -/
theorem ne_iff (c d : ContextFields A) :
    c ≠ d ↔ ∃ q, ¬ (c.answer q ↔ d.answer q) := by
  rw [Ne, eq_iff, not_forall]

end ContextFields

end SHIGURE.Reconstruction.Geometry
