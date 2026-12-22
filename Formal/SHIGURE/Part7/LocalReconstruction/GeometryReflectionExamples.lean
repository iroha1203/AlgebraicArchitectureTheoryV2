import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedExamples

/-! # Separating the three reflected readings and the diagram test (Example 22.2b)

## Implementation notes

Use the same six-layer records, parallel context arrows, and coefficient
projection throughout. Removing a single point of a realization predicate
leaves the constant actions lawful. This separates the inverse graph on
each carrier from reflection of its reading. Removing just the designated
cover separates its preservation from transport of pointwise requirements.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- Each flag independently permits reading the second point at its carrier. -/
def masked (s a o : Bool) : Realization Bool (fun _ _ : Unit => Bool) realizationTypes :=
  { realization with
    supports := fun _ x _ => x = false ∨ s = true
    axes := fun _ x => x = false ∨ a = true
    observables := fun _ x => x = false ∨ o = true }

/-- Since all actions are identities, no flag affects the object tests. -/
theorem masked_valid (s a o : Bool) : (masked s a o).Valid arrows base.member :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ => id, fun _ _ => id, fun _ _ => id,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The full six-layer object with selected points removed on the source side. -/
def maskedRecord (m : Mode) (s a o : Bool) : Refined m true Unit :=
  let X := refinedRecord m (ℤ × ℤ)
  { X with basic := { X.basic with
      data := { X.basic.data with realization := masked s a o }
      valid := { X.basic.valid with realization := masked_valid s a o } } }

/-- The same carrier maps preserve all readings in the forward direction. -/
theorem masked_preserves (m : Mode) (s a o : Bool) :
    RealMap.Preserves (f := OnArrows.identity (names ℤ).Arrow)
      (RealMap.identity m realizationTypes) (masked s a o) realization id := by
  cases m <;> exact ⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The full comparison in the directed convention still exists in either raw mode. -/
theorem masked_directed (m : Mode) (s a o : Bool) :
    ∃ f : (maskedRecord m s a o).basic ⟶ exampleRecord m ℤ,
      f.val.base.source = collapse.source := by
  have h := (projection m).property
  refine ⟨⟨⟨collapse, LawMap.identity laws, (projection m).val.context,
    chartMap m (RingHom.fst ℤ ℤ), RealMap.identity _ _⟩, ?_⟩, rfl⟩
  exact ⟨h.base, h.law, h.sensors, ⟨h.context.functor, h.context.natural, fun _ _ => rfl⟩,
    ⟨fun _ _ => id, fun _ _ => id, fun _ => id⟩, h.raw, masked_preserves m s a o⟩

/-- Removal of any one of the three points destroys reflection, despite both
graphs of each carrier comparison being diagonal. -/
theorem masked_reflects_iff (s a o : Bool) :
    RealMap.Reflects (f := OnArrows.identity (names ℤ).Arrow)
      (RealMap.identity .explicit realizationTypes) (masked s a o) realization id ↔
        s = true ∧ a = true ∧ o = true := by
  constructor
  · intro h
    have l : true = false → False := fun e => Bool.false_ne_true e.symm
    exact ⟨(h.support () true false trivial).resolve_left l,
      (h.axis () true trivial).resolve_left l, (h.observable () true trivial).resolve_left l⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun _ _ _ _ => Or.inr rfl, fun _ _ _ => Or.inr rfl, fun _ _ _ => Or.inr rfl⟩

/-- Keep exactly the same comparison graphs with the three readings varied. -/
def maskedMap (m : Mode) (s a o : Bool) :
    SignedMap (maskedRecord m s a o) (refinedRecord m ℤ) :=
  ⟨collapse, SignedLaw.identity laws, (projection m).val.context, OnArrows.identity _,
    chartMap m (RingHom.fst ℤ ℤ), RealMap.identity _ _⟩

/-- A signed comparison in fixed mode allows all choices. In explicit mode
the second point must be readable in each of the three source predicates. -/
theorem masked_signed_iff (m : Mode) (d s a o : Bool) :
    (maskedMap m s a o).Valid d ↔ (m = .explicit → s = true ∧ a = true ∧ o = true) := by
  constructor
  · rintro h rfl
    exact (masked_reflects_iff s a o).mp (h.readings rfl)
  · intro k
    have h := signed_valid m d
    refine ⟨h.base, h.generation, h.law, h.reflected, h.sensors,
      ⟨h.context.functor, h.context.natural, fun _ _ => rfl⟩, h.back, h.left, h.right,
      fun _ _ => id, fun _ _ => id, h.chosen, h.overlap, h.raw,
      masked_preserves m s a o, ?_⟩
    rintro rfl
    exact (masked_reflects_iff s a o).mpr (k rfl)

/-- Keep all the target's requirement and visibility data, removing its named cover only. -/
def noDiagrams (m : Mode) : Refined m true Unit :=
  let X := refinedRecord m ℤ
  { basic := { X.basic with
      data := { X.basic.data with
        coverage := { X.basic.data.coverage with chosen := fun _ => False } }
      valid := { X.basic.valid with
        coverage := fun _ h => h.elim
        gluing := fun _ _ h => h.elim } }
    rule := X.rule
    valid := { X.valid with
      pair := fun _ h => h.elim
      triple := fun _ h => h.elim } }

/-- The same maps are accepted precisely when preservation of the named diagrams
is dropped. All point requirements and all selected intersections still commute. -/
theorem diagram_test (m : Mode) :
    ∃ a : SignedMap (refinedRecord m (ℤ × ℤ)) (noDiagrams m), a.Valid false ∧ ¬ a.Valid true := by
  have h := signed_valid m false
  refine ⟨⟨collapse, SignedLaw.identity laws, (projection m).val.context, OnArrows.identity _,
    chartMap m (RingHom.fst ℤ ℤ), RealMap.identity _ _⟩, ?_, fun k => k.chosen rfl cover rfl⟩
  exact ⟨h.base, h.generation, h.law, h.reflected, h.sensors,
    ⟨h.context.functor, h.context.natural, fun _ _ => rfl⟩, h.back, h.left, h.right,
    fun _ _ => id, fun _ _ => id, (fun e => nomatch e), h.overlap, h.raw,
    h.realization, h.readings⟩

end SHIGURE.Reconstruction.Geometry.Examples
