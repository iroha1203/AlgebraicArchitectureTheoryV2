import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedRecovery

/-! # Intersection names on quotient comparisons (Example 22.2b)

## Implementation notes

We assemble a class of local comparisons by descending the map on representatives.
The equalities at the two endpoints transport the recovered coefficient projection
back to the original records. This tests the result on the actual projection
without requiring object recovery to hold by definitional equality.
For the two-patch example, every principal comparison has a unique class, so
changing one intersection name still prevents the ordinary identity from lifting.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- The quotient of Example 22.2b leaves the test for fullness of any subsequent
functor unchanged, since each principal object has the same name on the quotient. -/
theorem Choices.full_forget_comp_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (T : Choices C) (F : C ⥤ D) : (T.forget ⋙ F).Full ↔ F.Full := by
  constructor
  · intro h
    constructor
    intro X Y f
    obtain ⟨c, hc⟩ := h.map_surjective (X := ⟨X⟩) (Y := ⟨Y⟩) f
    exact ⟨T.erase X Y c, hc⟩
  · intro h
    haveI := T.fullyFaithful.full
    infer_instance

namespace Examples

/-- In both raw modes of Example 22.2b, a unique class on the local tables
recovers the noninvertible projection with its chosen intersection names. -/
theorem refinedProjection_after_quotient (m : Mode) :
    let P := Refined.presentation.{0,0} m true Unit
    let Q := Refined.choices.{0,0} m true Unit
    let T := Q.tables P
    let X := refinedRecord m (ℤ × ℤ)
    let Y := refinedRecord m ℤ
    ∃! c : T.Arrows (P.read X) (P.read Y),
      (P.homEquiv X Y).symm (T.erase (P.read X) (P.read Y) c) = refinedProjection m := by
  intro P Q T X Y
  let e := (T.erase (P.read X) (P.read Y)).trans (P.homEquiv X Y).symm
  obtain ⟨c, hc⟩ := e.surjective (refinedProjection m)
  exact ⟨c, hc, fun d hd => e.injective (hd.trans hc.symm)⟩

/-- The unique class of the original projection is still noninvertible. -/
theorem refinedProjection_class_not_iso (m : Mode) :
    ¬ IsIso ((Refined.choices.{0,0} m true Unit).classEquiv
      (Refined.presentation m true Unit) _ _ (refinedProjection m)) :=
  fun h => refinedProjection_not_iso m
    (((Refined.choices.{0,0} m true Unit).class_isIso_iff
      (Refined.presentation m true Unit) _ _ (refinedProjection m)).mp h)

/-- The changed intersection in the two-patch example still obstructs fullness
after taking classes of native comparisons in either raw convention. -/
theorem Visibility.forget_classes_not_full (m : Mode) :
    ¬ ((Refined.choices.{0,0} m false Unit).native.forget ⋙ Refined.forget m false Unit).Full :=
  fun h => forget_not_full m ((Choices.full_forget_comp_iff _ _).mp h)

/-- The same missing lift persists on the quotient of the local tables of
Example 22.2b, where the auxiliary identifications are recorded by graphs. -/
theorem Visibility.local_forget_classes_not_full (m : Mode) :
    let T := (Refined.choices.{0,0} m false Unit).tables (Refined.presentation m false Unit)
    ¬ (T.forget ⋙ LocalRefined.forget m false Unit).Full := by
  intro T h
  exact local_forget_not_full m ((T.full_forget_comp_iff _).mp h)

end Examples

end SHIGURE.Reconstruction.Geometry
