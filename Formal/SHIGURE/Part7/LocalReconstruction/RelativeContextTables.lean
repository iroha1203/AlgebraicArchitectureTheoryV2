import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagramGraphs

/-! # Restriction on retained primitive questions (Theorem 22.5)

## Implementation notes

The context map preserves the specified types, including the carriers
of all retained questions. Use the same graph entry at the image of
each arrow, without choosing preimages. This makes the restriction
compatible with changes of names and repetitions as well as inclusions.
The same operation on the pairs for a fixed diagram keeps both slots.
-/

noncomputable section

universe u v w z r s

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory

variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{z} C]
  {I : Type r} [Category.{s} I] (i : I ⥤ J)

namespace FunctorTables

/-- Retain exactly the questions selected on objects and arrows. -/
def restrict (t : FunctorTables J C) : FunctorTables I C where
  val :=
    { objects := t.val.objects.reindex i.obj
      maps :=
        { tables := t.val.maps.tables.reindex
            (fun z : GraphSlot (fun p : I × I => p.1 ⟶ p.2)
              (fun p => t.val.objects.value (i.obj p.1) ⟶ t.val.objects.value (i.obj p.2)) =>
            ⟨(i.obj z.1.1, i.obj z.1.2), i.map z.2.1, z.2.2⟩)
          total := fun p =>
            ⟨fun {_ _ _} h k => (t.val.maps.total (i.obj p.1, i.obj p.2)).1 h k,
              fun f => (t.val.maps.total (i.obj p.1, i.obj p.2)).2 (i.map f)⟩ } }
  property := by
    constructor
    · intro x
      change t.val.maps.graph (i.obj x, i.obj x) (i.map (𝟙 x)) (𝟙 _)
      rw [i.map_id]
      exact t.property.identity _
    · intro x y z f g F G h k
      change t.val.maps.graph (i.obj x, i.obj z) (i.map (f ≫ g)) (F ≫ G)
      rw [i.map_comp]
      exact t.property.composition (i.map f) (i.map g) F G h k

/-- Even a negative answer is preserved by selection. -/
theorem restrict_graph (t : FunctorTables J C) {x y : I} (f : x ⟶ y)
    (g : t.val.objects.value (i.obj x) ⟶ t.val.objects.value (i.obj y)) :
    (restrict i t).val.maps.graph (x, y) f g ↔
      t.val.maps.graph (i.obj x, i.obj y) (i.map f) g := Iff.rfl

/-- Restricting all the graphs and then assembling uses the original
transport at the retained arrow. -/
theorem restrict_assemble (t : FunctorTables J C) :
    (restrict i t).assemble = i ⋙ t.assemble := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((restrict i t).map_entry f _).mp
    ((restrict_graph i t f _).mpr ((t.map_entry (i.map f) _).mpr rfl))

/-- The reading square for a retained functor holds on the original tables. -/
theorem restrict_read (F : J ⥤ C) : restrict i (read F) = read (i ⋙ F) := by
  apply (equivalence (X := I) (Y := C)).symm.injective
  change (restrict i (read F)).assemble = (read (i ⋙ F)).assemble
  rw [restrict_assemble, assemble_read, assemble_read]

end FunctorTables

namespace NaturalTables

variable {F G : J ⥤ C}

/-- The retained fixed diagram uses the same two identification entries. -/
def restrict (t : NaturalTables F G) : NaturalTables (i ⋙ F) (i ⋙ G) :=
  ⟨t.entries.reindex i.obj, fun f => t.natural (i.map f)⟩

/-- At every retained vertex both arrows agree with the original entry. -/
theorem restrict_pair (t : NaturalTables F G) (x : I) :
    ((restrict i t).entries.value x).val = (t.entries.value (i.obj x)).val := rfl

/-- Selection of the inverse pairs commutes with assembly of the natural isomorphism. -/
theorem restrict_assemble (t : NaturalTables F G) :
    (restrict i t).assemble = CategoryTheory.Functor.isoWhiskerLeft i t.assemble := rfl

end NaturalTables

end SHIGURE.Reconstruction.Relative
