import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRealization

/-! # Directed and invertible realization comparisons (Example 22.2b)

## Implementation notes

The mode of the raw chart comparison also specifies which realization
graphs are required. In the explicit mode the backward graphs of all
three components remain part of the table. In the fixed mode each
component can be noninjective. Naturality is imposed on the actual image
of each arrow under the context functor in both cases.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

namespace Mode

variable {X Y Z : Type u}

/-- The actual data required of one realization component. -/
def Component (m : Mode) (X Y : Type u) : Type u :=
  match m with
  | .fixed => X → Y
  | .explicit => X ≃ Y

/-- A single directed graph or two inverse graphs according to the chosen convention. -/
def componentRows (m : Mode) (X Y : Type u) : Rows.{u,u} (m.Component X Y) :=
  match m with
  | .fixed => Rows.graph X Y
  | .explicit => Rows.bijection X Y

/-- Recover the forward image from either type of comparison. -/
def apply (m : Mode) : m.Component X Y → X → Y :=
  match m with
  | .fixed => id
  | .explicit => fun e => (show X ≃ Y from e).toFun

/-- The identity uses the diagonal in every retained direction. -/
def unit (m : Mode) (X : Type u) : m.Component X X :=
  match m with
  | .fixed => id
  | .explicit => Equiv.refl X

/-- Composition of realization maps. -/
def thenMap (m : Mode) : m.Component X Y → m.Component Y Z → m.Component X Z :=
  match m with
  | .fixed => fun f g => g ∘ f
  | .explicit => fun f g => f.trans g

/-- Composition evaluates in the same direction for the two conventions. -/
theorem apply_comp (m : Mode) (f : m.Component X Y) (g : m.Component Y Z) (x : X) :
    m.apply (m.thenMap f g) x = m.apply g (m.apply f x) := by cases m <;> rfl

/-- The explicit convention recovers the actual inverse on each realization carrier. -/
theorem inverse_value (f : (componentRows .explicit X Y).Data) (x : X) (y : Y) :
    MapTable.graph f.val.2 () y x ↔ ((Rows.bijection X Y).assemble f).symm y = x :=
  Rows.bijection_backward f x y

end Mode

/-- The three realization comparisons at each actual context. -/
structure RealMap (m : Mode) {C D : Type u} (f : C → D) (U : RealTypes C) (V : RealTypes D) where
  /-- Comparison on supports. -/
  support : ∀ i, m.Component (U.Support i) (V.Support (f i))
  /-- Comparison on axes. -/
  axis : ∀ i, m.Component (U.Axis i) (V.Axis (f i))
  /-- Comparison on observable values. -/
  observable : ∀ i, m.Component (U.Observable i) (V.Observable (f i))

namespace RealMap

variable {m : Mode} {A B H C D J : Type u} {U : RealTypes C} {V : RealTypes D}
  {W : RealTypes J} {E : C → C → Type u} {F : D → D → Type u} {G : J → J → Type u}

/-- All independent graphs of the chosen convention. -/
def rows (m : Mode) (f : C → D) (U : RealTypes C) (V : RealTypes D) :
    Rows (RealMap m f U V) :=
  ((Rows.family fun i => m.componentRows (U.Support i) (V.Support (f i))).pair
    ((Rows.family fun i => m.componentRows (U.Axis i) (V.Axis (f i))).pair
      (Rows.family fun i => m.componentRows (U.Observable i) (V.Observable (f i))))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => (a.support, a.axis, a.observable)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Realization identity. -/
def identity (m : Mode) (U : RealTypes C) : RealMap m id U U :=
  ⟨fun _ => m.unit _, fun _ => m.unit _, fun _ => m.unit _⟩

/-- Composition computes each image in the context determined by the previous graph. -/
def comp {f : C → D} {g : D → J} (a : RealMap m f U V) (b : RealMap m g V W) :
    RealMap m (g ∘ f) U W :=
  ⟨fun i => m.thenMap (a.support i) (b.support _),
    fun i => m.thenMap (a.axis i) (b.axis _),
    fun i => m.thenMap (a.observable i) (b.observable _)⟩

/-- Preservation of the three predicates and naturality of all three actions. -/
structure Preserves {f : OnArrows E F} (a : RealMap m f.obj U V)
    (r : Realization A E U) (s : Realization B F V) (atom : A → B) : Prop where
  /-- Support readings include the underlying Atom comparison. -/
  support : ∀ i x y, r.supports i x y →
    s.supports (f.obj i) (m.apply (a.support i) x) (atom y)
  /-- Axis readings are preserved forwards. -/
  axis : ∀ i x, r.axes i x → s.axes (f.obj i) (m.apply (a.axis i) x)
  /-- Observable readings are preserved forwards. -/
  observable : ∀ i x, r.observables i x → s.observables (f.obj i) (m.apply (a.observable i) x)
  /-- The support square commutes for each arrow. -/
  push : ∀ {i j} (u : E i j) x, m.apply (a.support j) (r.push u x) =
    s.push (f.map u) (m.apply (a.support i) x)
  /-- The axis square commutes for each arrow. -/
  axes : ∀ {i j} (u : E i j) x, m.apply (a.axis j) (r.axis u x) =
    s.axis (f.map u) (m.apply (a.axis i) x)
  /-- The observable square uses contravariant actions on the two sides. -/
  pull : ∀ {i j} (u : E i j) y, m.apply (a.observable i) (r.pull u y) =
    s.pull (f.map u) (m.apply (a.observable j) y)

/-- Identity preserves readings and is natural in every context. -/
theorem preserves_id (m : Mode) (r : Realization A E U) :
    Preserves (f := OnArrows.identity E) (identity m U) r r id := by
  cases m <;> exact ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => id,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- All six tests compose on the actual, possibly parallel, context arrows. -/
theorem Preserves.comp {f : OnArrows E F} {g : OnArrows F G}
    {a : RealMap m f.obj U V} {b : RealMap m g.obj V W}
    {r : Realization A E U} {s : Realization B F V} {t : Realization H G W}
    {u : A → B} {v : B → H} (h : Preserves (f := f) a r s u) (k : Preserves (f := g) b s t v) :
    Preserves (f := f.comp g) (a.comp b) r t (v ∘ u) := by
  constructor <;> intros <;> simp only [RealMap.comp, Mode.apply_comp]
  · exact k.support _ _ _ (h.support _ _ _ ‹_›)
  · exact k.axis _ _ (h.axis _ _ ‹_›)
  · exact k.observable _ _ (h.observable _ _ ‹_›)
  · rw [h.push, k.push]
    rfl
  · rw [h.axes, k.axes]
    rfl
  · rw [h.pull, k.pull]
    rfl

end RealMap

end SHIGURE.Reconstruction.Geometry
