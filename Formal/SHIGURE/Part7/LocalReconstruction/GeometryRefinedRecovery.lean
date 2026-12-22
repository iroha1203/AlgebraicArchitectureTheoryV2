import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLocalRefined
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedMapExamples
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRuleMapExamples

/-! # Directed comparisons of refined geometry tables (Example 22.2b)

## Implementation notes

The coefficient projection tests recovery with gluing in both raw modes.
Reading reflects isomorphisms, so the same comparison detects noninvertibility
without constructing an inverse graph. For the two-patch example, the commuting
square of readings transfers the missing lift of the identity to tables. This
keeps the obstruction tied to the single changed intersection entry and avoids
choosing representatives of the local objects a second time.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- Read the projection of Example 22.2b at its actual table endpoints, retaining
the intersection rule in either raw comparison mode. -/
def localRefinedProjection (m : Mode) :
    LocalRefined.read (refinedRecord m (ℤ × ℤ)) ⟶ LocalRefined.read (refinedRecord m ℤ) :=
  LocalRefined.homEquiv _ _ (refinedProjection m)

/-- Formula (22.2) recovers the whole projection of Example 22.2b, including
its directed source and coefficient components. -/
theorem refinedProjection_recovered (m : Mode) :
    (LocalRefined.homEquiv (refinedRecord m (ℤ × ℤ)) (refinedRecord m ℤ)).symm
      (localRefinedProjection m) = refinedProjection m :=
  (LocalRefined.homEquiv _ _).symm_apply_apply _

/-- The projection of Example 22.2b remains noninvertible on the refined tables
because the reading equivalence reflects isomorphisms. -/
theorem localRefinedProjection_not_iso (m : Mode) : ¬ IsIso (localRefinedProjection m) := by
  intro h
  let e := Cat.equivOfIso (LocalRefined.iso.{0,0} m true Unit)
  haveI : IsIso (e.functor.map (refinedProjection m)) := h
  exact refinedProjection_not_iso m (isIso_of_reflects_iso (refinedProjection m) e.functor)

/-- In the two-patch example without gluing, fullness on tables would lift the
ordinary identity across the changed rule, contradicting `Visibility.forget_not_full`. -/
theorem Visibility.local_forget_not_full (m : Mode) :
    ¬ (LocalRefined.forget.{0,0} m false Unit).Full := by
  intro h
  haveI : (LocalRefined.iso.{0,0} m false Unit).hom.toFunctor.Full :=
    (Cat.equivOfIso (LocalRefined.iso.{0,0} m false Unit)).full_functor
  haveI : (LocalRecord.iso.{0,0} m false Unit).hom.toFunctor.Faithful :=
    (Cat.equivOfIso (LocalRecord.iso.{0,0} m false Unit)).faithful_functor
  exact Visibility.forget_not_full m
    (Functor.Full.of_comp_faithful_iso (eqToIso (LocalRefined.read_forget.{0,0} m false Unit).symm))

end SHIGURE.Reconstruction.Geometry.Examples
