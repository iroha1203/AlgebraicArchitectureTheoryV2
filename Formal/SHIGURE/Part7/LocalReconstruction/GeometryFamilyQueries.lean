import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedQueries

/-! # Derived family and configuration comparisons (Example 22.2b)

## Implementation notes

In addition to individual Atom pairs, a query may name a whole family
or a formation input. Its answer is forced by the Atom tests. There is
no assertion that equality of two infinite families is decidable from
finitely many Atom tests. For composite fragments the family match is
itself a named query, and its intermediate name is the actual image.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}
  {X Y : SignedRecord.{u,v} m glue diagrams L} (f : X ⟶ Y)

/-- Family matching uses direct image along the same Atom bijection. -/
theorem family_iff (p : X.record.basic.names.Atom → Prop)
    (q : Y.record.basic.names.Atom → Prop) :
    answer f (.forward (.family p) (.family q)) ↔
      ∀ y, q y ↔ ∃ x, p x ∧ answer f (.forward (.atom x) (.atom y)) := by
  rw [forward_iff]
  let e := f.val.base.atom
  have test (y : Y.record.basic.names.Atom) :
      (∃ x, p x ∧ answer f (.forward (.atom x) (.atom y))) ↔ p (e.symm y) := by
    constructor
    · rintro ⟨x, h, hx⟩
      have eq : e x = y := Forward.atom.inj ((forward_iff _ _ _).mp hx)
      rw [← eq, Equiv.symm_apply_apply]
      exact h
    · intro h
      exact ⟨_, h, (forward_iff _ _ _).mpr
        (congrArg (Forward.atom (D := Y.record.basic.names)) (e.apply_symm_apply y))⟩
  constructor
  · intro h y
    have hp : p ∘ e.symm = q := Forward.family.inj h
    exact (iff_of_eq (congrFun hp.symm y)).trans (test y).symm
  · intro h
    have hp : p ∘ e.symm = q := funext fun y => propext ((test y).symm.trans (h y).symm)
    exact congrArg Forward.family hp

/-- At a finite family the derived query is exactly the family used for
the two lower relations. -/
theorem finite_family_iff (s : Finset X.record.basic.names.Atom)
    (t : Finset Y.record.basic.names.Atom) :
    answer f (.forward (.family (· ∈ s)) (.family (· ∈ t))) ↔
      f.val.base.family s = t := by
  rw [family_iff]
  have mem y : y ∈ f.val.base.family s ↔
      ∃ x, x ∈ s ∧ answer f (.forward (.atom x) (.atom y)) := by
    exact Finset.mem_map.trans (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => congrArg (Forward.atom (D := Y.record.basic.names)) h,
        fun h => Forward.atom.inj ((forward_iff _ _ _).mp h)⟩)
  exact ⟨fun h => Finset.ext fun y => (mem y).trans (h y).symm,
    fun h y => (iff_of_eq (congrArg (y ∈ ·) h.symm)).trans (mem y)⟩

/-- Matching formation inputs uses all three predicates, independently of
any names accidentally shared by two objects. -/
theorem configuration_iff (c : Configuration X.record.basic.names.Atom)
    (d : Configuration Y.record.basic.names.Atom) :
    answer f (.forward (.configuration c) (.configuration d)) ↔
      (∀ x, c.member x ↔ d.member (f.val.base.atom x)) ∧
      (∀ x y, c.related x y ↔ d.related (f.val.base.atom x) (f.val.base.atom y)) ∧
      (∀ x y, c.identified x y ↔ d.identified (f.val.base.atom x) (f.val.base.atom y)) := by
  rw [forward_iff, ← Configuration.transport_eq_iff]
  exact ⟨fun h => Forward.configuration.inj h, congrArg Forward.configuration⟩

/-- The configuration belonging to an actual object always has the prescribed
image, including on noninvertible morphisms. -/
theorem configuration_object (i : X.record.basic.names.Object) :
    answer f (.forward (.configuration (X.record.basic.data.operations.formation.config i))
      (.configuration
        (Y.record.basic.data.operations.formation.config (f.val.base.objects.obj i)))) :=
  (forward_iff _ _ _).mpr (congrArg Forward.configuration (f.property.base.config i))

end SHIGURE.Reconstruction.Geometry.SignedQuery
