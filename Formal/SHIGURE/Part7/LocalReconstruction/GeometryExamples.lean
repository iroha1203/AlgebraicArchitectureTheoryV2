import Formal.SHIGURE.Part7.LocalReconstruction.GeometryAuxiliary
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawIdentity

/-! # Recovery of an actual noninvertible map and its quotient class (Example 22.2b)

## Implementation notes

Both conventions use the same six-layer records and the same coefficient
projection. They retain the comparison in the category of tables. Different
values of the auxiliary bijection on unobserved points give different
representatives and the same quotient class. Thus neither invertibility
of all components nor uniqueness of a presentation is hidden in the result.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- The independent local comparison of the two concrete complete records. -/
def localProjection (m : Mode) :
    LocalRecord.read (exampleRecord m (ℤ × ℤ)) ⟶ LocalRecord.read (exampleRecord m ℤ) :=
  LocalRecord.homEquiv _ _ (projection m)

/-- Every primitive comparison is recovered, including the noninjective source and
coefficient maps. -/
theorem projection_recovered (m : Mode) :
    (LocalRecord.homEquiv (exampleRecord m (ℤ × ℤ)) (exampleRecord m ℤ)).symm
      (localProjection m) = projection m :=
  (LocalRecord.homEquiv _ _).symm_apply_apply _

/-- The table comparison itself cannot be invertible. -/
theorem local_not_iso (m : Mode) : ¬ IsIso (localProjection m) := by
  intro h
  let e := Cat.equivOfIso (LocalRecord.iso.{0,0} m true Unit)
  haveI : IsIso (e.functor.map (projection m)) := h
  exact projection_not_iso m (isIso_of_reflects_iso (projection m) e.functor)

/-- Changing just the chosen local-data bijection changes the complete local comparison. -/
theorem local_exchange_distinct :
    LocalRecord.homEquiv _ _ exchanged ≠ localProjection .explicit :=
  fun h => exchange_distinct ((LocalRecord.homEquiv _ _).injective h)

/-- The native category of our example equipped with the optional witness data. -/
abbrev witnesses (m : Mode) := Auxiliary.native.{0,0} m true Unit

/-- A choice on the only observed value extends to a presentation. -/
def present (m : Mode) (e : Option Bool ≃ Option Bool) (h : e none = none) :
    (witnesses m).Representative (exampleRecord m (ℤ × ℤ)) (exampleRecord m ℤ) :=
  ⟨projection m, ⟨⟨fun _ => e, fun _ _ => h⟩⟩⟩

/-- Actual distinct presentations of the noninvertible comparison become equal
under exactly the principal-component relation. -/
theorem different_choices (m : Mode) :
    ∃ a b : (witnesses m).Representative (exampleRecord m (ℤ × ℤ)) (exampleRecord m ℤ),
      a ≠ b ∧ Quotient.mk ((witnesses m).same _ _) a = Quotient.mk ((witnesses m).same _ _) b ∧
      a.1 = projection m ∧ b.1 = projection m := by
  obtain ⟨e, f, h, k⟩ := LawMap.Witness.choices_differ
  refine ⟨present m e (k ()).1, present m f (k ()).2, ?_,
    ((witnesses m).equal_iff _ _).mpr rfl, rfl, rfl⟩
  intro p
  apply h
  exact congrArg (fun a : (witnesses m).Representative
    (exampleRecord m (ℤ × ℤ)) (exampleRecord m ℤ) =>
      (show Option Bool ≃ Option Bool from a.2.down.identify ())) p

/-- Read the actual native principal map after transporting a class across the quotient
comparison, then take the unique primitive graph at its original table endpoints. -/
def classGraph {m : Mode} {glue : Bool} {L : Type*}
    {X Y : LocalRecord m glue L} (c : (Auxiliary.tables m glue L).Arrows X Y) : X ⟶ Y :=
  (LocalRecord.fullyFaithful m glue L).preimage
    ((Auxiliary.native m glue L).erase X.realize Y.realize (Auxiliary.classes X Y c))

/-- Transporting the class and reading back its graph erases just the extra choice. -/
theorem classGraph_eq {m : Mode} {glue : Bool} {L : Type*}
    {X Y : LocalRecord m glue L} (c : (Auxiliary.tables m glue L).Arrows X Y) :
    classGraph c = (Auxiliary.tables m glue L).erase X Y c := by
  rw [classGraph, Auxiliary.erase_classes]
  exact (LocalRecord.fullyFaithful m glue L).preimage_map _

/-- The noninvertible comparison has a quotient class. Its principal graph recovers
the projection, and reading the class gives the same arrow as assembling the graph. -/
theorem projection_after_quotient (m : Mode) :
    let X := LocalRecord.read (exampleRecord m (ℤ × ℤ))
    let Y := LocalRecord.read (exampleRecord m ℤ)
    let T := Auxiliary.tables.{0,0} m true Unit
    ∃ c : T.Arrows X Y, T.erase X Y c = localProjection m ∧
      classGraph (X := X) (Y := Y) c = localProjection m := by
  intro X Y T
  obtain ⟨c, h⟩ := (T.erase X Y).surjective (localProjection m)
  exact ⟨c, h, (classGraph_eq (X := X) (Y := Y) c).trans h⟩

end SHIGURE.Reconstruction.Geometry.Examples
