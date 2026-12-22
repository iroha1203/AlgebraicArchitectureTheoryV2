import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleComparisons

/-! # Noninvertible maps preserving every chosen intersection (Example 22.2b)

## Implementation notes

The single context has a unique name for all intersections. The tag
collapse and coefficient projection still distinguish noninvertible maps
from changes of chart data. The reflected predicates compare the same
two generated objects used by the directed map.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- The original coefficient projection retains each chosen intersection. -/
theorem projection_preserves (m : Mode) :
    (refinedRecord m (ℤ × ℤ)).Preserves (refinedRecord m ℤ) (projection m).val :=
  fun _ _ _ => rfl

/-- No new choice is needed to lift the projection. -/
def refinedProjection (m : Mode) : refinedRecord m (ℤ × ℤ) ⟶ refinedRecord m ℤ :=
  ⟨(projection m).val, (projection m).property, projection_preserves m⟩

/-- The lifted projection cannot be an isomorphism, since forgetting the
intersection operation would then give an isomorphism of ordinary records. -/
theorem refinedProjection_not_iso (m : Mode) : ¬ IsIso (refinedProjection m) := by
  intro h
  letI := h
  exact projection_not_iso m
    (inferInstanceAs (IsIso ((Refined.forget m true Unit).map (refinedProjection m))))

/-- The tag collapse also reflects every admission and each relation. -/
theorem reflects : collapse.Reflects base operations base operations where
  extract _ _ := id
  related X x y h := by
    change operations.related (X.map (Function.Embedding.refl _)) x y at h
    rw [Finset.map_refl] at h
    exact h
  identified X x y h := by
    change operations.identified (X.map (Function.Embedding.refl _)) x y at h
    rw [Finset.map_refl] at h
    exact h

/-- The same arrow compares the selected objects themselves. -/
theorem projection_generated (m : Mode) :
    (refinedProjection m).val.base.objects.obj (exampleRecord m (ℤ × ℤ)).selected =
      (exampleRecord m ℤ).selected :=
  Refined.generated _ reflects

/-- The strengthened reading still recovers the noninvertible projection. -/
theorem recover_projection (m : Mode) :
    ∃! t : (Refined.exactComparisons (refinedRecord m (ℤ × ℤ)) (refinedRecord m ℤ)).Data,
      (Refined.exactComparisons _ _).assemble t = ⟨refinedProjection m, reflects⟩ := by
  let r := Refined.exactComparisons (refinedRecord m (ℤ × ℤ)) (refinedRecord m ℤ)
  refine ⟨r.assemble.symm ⟨refinedProjection m, reflects⟩, r.assemble.apply_symm_apply _, ?_⟩
  intro t ht
  exact r.assemble.injective (ht.trans (r.assemble.apply_symm_apply _).symm)

end SHIGURE.Reconstruction.Geometry.Examples
