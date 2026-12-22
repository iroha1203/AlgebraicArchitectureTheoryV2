import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRealizationMaps

/-! # Reflection of realization readings in Example 22.2b

## Implementation notes

The explicit convention retains a pair of inverse graphs for each realization
carrier. A bijection of carriers alone can send a point with a negative reading
to a point with a positive one. `Reflects` tests the reverse implications at the
same images used by `Preserves`, which already checks the forward implications
and naturality. Keeping these tests separate avoids duplicating the action laws.

`Exact` requires reflection only in the explicit convention. Requiring it for
every comparison would exclude directed maps allowed by the fixed convention.
The inverse reading formulas use the retained fiber and Atom graphs at the
image context, so the context map itself can be noninvertible.
-/

universe u

namespace SHIGURE.Reconstruction.Geometry.RealMap

variable {m : Mode} {A B H C D J : Type u} {U : RealTypes C} {V : RealTypes D}
  {W : RealTypes J} {E : C → C → Type u} {F : D → D → Type u} {G : J → J → Type u}

/-- The reverse reading tests on the realization and Atom images of Example 22.2b. -/
structure Reflects {f : OnArrows E F} (a : RealMap m f.obj U V)
    (r : Realization A E U) (s : Realization B F V) (atom : A → B) : Prop where
  /-- Reflect support membership at the image of the same Atom. -/
  support : ∀ i x y, s.supports (f.obj i) (m.apply (a.support i) x) (atom y) →
    r.supports i x y
  /-- Reflect the reading of an axis at its image context. -/
  axis : ∀ i x, s.axes (f.obj i) (m.apply (a.axis i) x) → r.axes i x
  /-- Reflect the reading of a realized observable at its image context. -/
  observable : ∀ i x, s.observables (f.obj i) (m.apply (a.observable i) x) → r.observables i x

/-- The additional reading condition for the chosen raw convention of Example 22.2b. -/
def Exact {f : OnArrows E F} (a : RealMap m f.obj U V)
    (r : Realization A E U) (s : Realization B F V) (atom : A → B) : Prop :=
  m = .explicit → Reflects (f := f) a r s atom

/-- Directed comparisons in the fixed convention need only the tests in `Preserves`. -/
theorem exact_fixed {f : OnArrows E F} (a : RealMap .fixed f.obj U V)
    (r : Realization A E U) (s : Realization B F V) (atom : A → B) :
    Exact (f := f) a r s atom :=
  fun h => nomatch h

/-- In the explicit convention `Exact` checks all three reverse implications. -/
theorem exact_explicit_iff {f : OnArrows E F} (a : RealMap .explicit f.obj U V)
    (r : Realization A E U) (s : Realization B F V) (atom : A → B) :
    Exact (f := f) a r s atom ↔ Reflects (f := f) a r s atom :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- The diagonal comparisons of Example 22.2b meet the reading condition in either mode. -/
theorem exact_id (m : Mode) (r : Realization A E U) :
    Exact (f := OnArrows.identity E) (identity m U) r r id := by
  rintro rfl
  exact ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => id⟩

/-- Reflection along a composite uses the two tests in reverse order at the intermediate
context and, for supports, at the intermediate Atom. -/
theorem Exact.comp {f : OnArrows E F} {g : OnArrows F G}
    {a : RealMap m f.obj U V} {b : RealMap m g.obj V W}
    {r : Realization A E U} {s : Realization B F V} {t : Realization H G W}
    {u : A → B} {v : B → H} (h : Exact (f := f) a r s u) (k : Exact (f := g) b s t v) :
    Exact (f := f.comp g) (a.comp b) r t (v ∘ u) := by
  rintro rfl
  exact ⟨fun i x y p => (h rfl).support i x y ((k rfl).support _ _ _ p),
    fun i x p => (h rfl).axis i x ((k rfl).axis _ _ p),
    fun i x p => (h rfl).observable i x ((k rfl).observable _ _ p)⟩

variable {f : OnArrows E F} {a : RealMap .explicit f.obj U V}
  {r : Realization A E U} {s : Realization B F V} {atom : A → B}

/-- The two explicit reading tests identify support answers along both forward graphs. -/
theorem Exact.support_iff (h : Exact (f := f) a r s atom)
    (p : Preserves (f := f) a r s atom) (i : C) (x : U.Support i) (y : A) :
    r.supports i x y ↔ s.supports (f.obj i) (Equiv.toFun (a.support i) x) (atom y) :=
  ⟨p.support i x y, (h rfl).support i x y⟩

/-- The explicit comparison identifies axis answers at each forward image. -/
theorem Exact.axis_iff (h : Exact (f := f) a r s atom)
    (p : Preserves (f := f) a r s atom) (i : C) (x : U.Axis i) :
    r.axes i x ↔ s.axes (f.obj i) (Equiv.toFun (a.axis i) x) :=
  ⟨p.axis i x, (h rfl).axis i x⟩

/-- The explicit comparison identifies realized observable answers at each forward image. -/
theorem Exact.observable_iff (h : Exact (f := f) a r s atom)
    (p : Preserves (f := f) a r s atom) (i : C) (x : U.Observable i) :
    r.observables i x ↔ s.observables (f.obj i) (Equiv.toFun (a.observable i) x) :=
  ⟨p.observable i x, (h rfl).observable i x⟩

/-- The retained Atom and support bijections recover a reading at any target pair. -/
theorem Exact.support_symm_iff {e : A ≃ B} (h : Exact (f := f) a r s e)
    (p : Preserves (f := f) a r s e) (i : C) (x : V.Support (f.obj i)) (y : B) :
    s.supports (f.obj i) x y ↔ r.supports i (Equiv.symm (a.support i) x) (e.symm y) := by
  rw [h.support_iff p, Equiv.toFun_as_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The specified inverse axis comparison reads any target axis in the source fiber. -/
theorem Exact.axis_symm_iff (h : Exact (f := f) a r s atom)
    (p : Preserves (f := f) a r s atom) (i : C) (x : V.Axis (f.obj i)) :
    s.axes (f.obj i) x ↔ r.axes i (Equiv.symm (a.axis i) x) := by
  rw [h.axis_iff p, Equiv.toFun_as_coe, Equiv.apply_symm_apply]

/-- The inverse observable comparison reads any target value in the source fiber. -/
theorem Exact.observable_symm_iff (h : Exact (f := f) a r s atom)
    (p : Preserves (f := f) a r s atom) (i : C) (x : V.Observable (f.obj i)) :
    s.observables (f.obj i) x ↔ r.observables i (Equiv.symm (a.observable i) x) := by
  rw [h.observable_iff p, Equiv.toFun_as_coe, Equiv.apply_symm_apply]

/-- At every true inverse graph entry in Example 22.2b the target and source agree
on the reading. The support test uses the inverse Atom entry of the base layer. -/
theorem inverse_readings (d : (rows .explicit f.obj U V).Data) (e : (Rows.bijection A B).Data)
    (h : Exact (f := f) ((rows .explicit f.obj U V).assemble d) r s
      ((Rows.bijection A B).assemble e))
    (p : Preserves (f := f) ((rows .explicit f.obj U V).assemble d) r s
      ((Rows.bijection A B).assemble e)) (i : C) :
    (∀ x y z w, (d.1 i).val.2.graph () y x → e.val.2.graph () w z →
      (s.supports (f.obj i) y w ↔ r.supports i x z)) ∧
    (∀ x y, (d.2.1 i).val.2.graph () y x → (s.axes (f.obj i) y ↔ r.axes i x)) ∧
    (∀ x y, (d.2.2 i).val.2.graph () y x →
      (s.observables (f.obj i) y ↔ r.observables i x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z w hx hz
    rw [← (Mode.inverse_value (d.1 i) x y).mp hx, ← (Rows.bijection_backward e z w).mp hz]
    exact h.support_symm_iff p i y w
  · intro x y hx
    rw [← (Mode.inverse_value (d.2.1 i) x y).mp hx]
    exact h.axis_symm_iff p i y
  · intro x y hx
    rw [← (Mode.inverse_value (d.2.2 i) x y).mp hx]
    exact h.observable_symm_iff p i y

end SHIGURE.Reconstruction.Geometry.RealMap
