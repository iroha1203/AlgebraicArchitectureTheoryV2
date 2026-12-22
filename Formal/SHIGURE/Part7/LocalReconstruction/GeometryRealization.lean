import Formal.SHIGURE.Part7.LocalReconstruction.GeometryStructure

/-! # Realization entries on actual context arrows (Example 22.2b)

## Implementation notes

Support and axis actions are covariant. The observable action is
contravariant. These observable carriers are part of the realization,
independent of the context rings. All arrows occur as graph indices,
including parallel arrows. No action is inferred from an inequality
between objects.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- Three independently declared types at each context. -/
structure RealTypes (C : Type u) where
  /-- Local supports. -/
  Support : C → Type u
  /-- Local axes. -/
  Axis : C → Type u
  /-- Realized observables. -/
  Observable : C → Type u

/-- Type names themselves are recorded one by one. -/
def RealTypes.rows (C : Type u) : Rows (RealTypes C) :=
  let types := Rows.entries fun _ : C => Type u
  (types.pair (types.pair types)).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun t => (t.Support, t.Axis, t.Observable)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Readings and independent actions at each specified arrow. -/
structure Realization (A : Type u) {C : Type u} (E : C → C → Type u) (T : RealTypes C) where
  /-- Which Atoms are read by a support. -/
  supports : ∀ c, T.Support c → A → Prop
  /-- Readable axes. -/
  axes : ∀ c, T.Axis c → Prop
  /-- Readable observables. -/
  observables : ∀ c, T.Observable c → Prop
  /-- Forward support action. -/
  push : ∀ {i j}, E i j → T.Support i → T.Support j
  /-- Forward axis action. -/
  axis : ∀ {i j}, E i j → T.Axis i → T.Axis j
  /-- Backward observable action. -/
  pull : ∀ {i j}, E i j → T.Observable j → T.Observable i

namespace Realization

variable {A C : Type u} {E : C → C → Type u} {T : RealTypes C}

/-- The action, typing and reading conditions, on point values only. -/
structure Valid (r : Realization A E T) (s : Composition E) (member : A → Prop) : Prop where
  /-- A support reads only Atoms from the selected family. -/
  selected : ∀ c x a, r.supports c x a → member a
  /-- Transport preserves a reading of the same Atom. -/
  supports : ∀ {i j} (f : E i j) x a, r.supports i x a → r.supports j (r.push f x) a
  /-- Axes are transported forwards. -/
  axes : ∀ {i j} (f : E i j) x, r.axes i x → r.axes j (r.axis f x)
  /-- Observables are transported backwards. -/
  observables : ∀ {i j} (f : E i j) x, r.observables j x → r.observables i (r.pull f x)
  /-- Identity on supports. -/
  push_unit : ∀ i x, r.push (s.unit i) x = x
  /-- Identity on axes. -/
  axis_unit : ∀ i x, r.axis (s.unit i) x = x
  /-- Identity on observables. -/
  pull_unit : ∀ i x, r.pull (s.unit i) x = x
  /-- Composition on supports. -/
  push_mul : ∀ {i j k} (f : E i j) (g : E j k) x,
    r.push (s.mul f g) x = r.push g (r.push f x)
  /-- Composition on axes. -/
  axis_mul : ∀ {i j k} (f : E i j) (g : E j k) x,
    r.axis (s.mul f g) x = r.axis g (r.axis f x)
  /-- Composition on observables. -/
  pull_mul : ∀ {i j k} (f : E i j) (g : E j k) x,
    r.pull (s.mul f g) x = r.pull f (r.pull g x)

/-- All positive and negative answers of the three reading predicates. -/
def readings (A : Type u) (T : RealTypes C) :
    Rows ((∀ c, T.Support c → A → Prop) ×
      (∀ c, T.Axis c → Prop) × (∀ c, T.Observable c → Prop)) :=
  ((Rows.family fun c => Rows.entries fun _ : T.Support c × A => Prop).pair
    ((Rows.family fun c => Rows.entries fun _ : T.Axis c => Prop).pair
      (Rows.family fun c => Rows.entries fun _ : T.Observable c => Prop))).pack
    { toFun := fun p => ((fun c x a => p.1 c (x, a)), p.2)
      invFun := fun p => ((fun c x => p.1 c x.1 x.2), p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The three actions use separate graphs with the correct variances. -/
def entries (A : Type u) (E : C → C → Type u) (T : RealTypes C) :
    Rows (Realization A E T) :=
  let fwd := fun X : C → Type u => Rows.family fun i => Rows.family fun j =>
    Rows.family fun _ : E i j => Rows.graph (X i) (X j)
  let bwd := Rows.family fun i => Rows.family fun j =>
    Rows.family fun _ : E i j => Rows.graph (T.Observable j) (T.Observable i)
  ((readings A T).pair ((fwd T.Support).pair ((fwd T.Axis).pair bwd))).pack
    { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2,
        fun {i j} => t.2.1 i j, fun {i j} => t.2.2.1 i j, fun {i j} => t.2.2.2 i j⟩
      invFun := fun r => ((r.supports, r.axes, r.observables), @r.push, @r.axis, @r.pull)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reconstruction over the actual earlier composition and family tables. -/
def rows (T : RealTypes C) (s : Composition E) (member : A → Prop) :
    Rows {r : Realization A E T // r.Valid s member} :=
  (entries A E T).check fun r => r.Valid s member

end Realization

end SHIGURE.Reconstruction.Geometry
