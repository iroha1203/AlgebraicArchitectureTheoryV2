import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedCategory
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedMapExamples

/-! # Recovering signed comparisons with noninvertible components (Example 22.2b)

## Implementation notes

The same comparison collapses two source points, collapses the tags on
each configuration, and projects the integer product to its first factor.
All three failures of injectivity survive the exact conditions on law
indices and signature coordinates, context equivalence and all charts.
This includes preservation of the specified cover when it is requested.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

open CategoryTheory

/-- The six-layer object with its single choice of intersection. -/
def signedRecord (m : Mode) (diagrams : Bool) (R : Type) [CommRing R] :
    SignedRecord m true diagrams Unit :=
  ⟨refinedRecord m R⟩

/-- The signed comparison of the chosen diagrams at both endpoints. -/
def signedMap (m : Mode) :
    SignedMap (refinedRecord m (ℤ × ℤ)) (refinedRecord m ℤ) :=
  ⟨collapse, SignedLaw.identity laws, (projection m).val.context, OnArrows.identity _,
    chartMap m (RingHom.fst ℤ ℤ), RealMap.identity _ _⟩

/-- The noninjective coefficient projection passes all exact comparison tests. -/
theorem signed_valid (m : Mode) (diagrams : Bool) : (signedMap m).Valid diagrams := by
  have h := (projection m).property
  have k := OnArrows.returns_id arrows_valid
  exact ⟨h.base, reflects, h.law, ⟨fun _ _ => id, fun _ => id⟩, h.sensors,
    ⟨h.context.functor, h.context.natural, fun _ _ => rfl⟩,
    k.reverse, k.left, k.right, fun _ _ => id, fun _ _ => id,
    fun _ => h.coverage.chosen, fun _ _ _ => ⟨true, true, rfl, rfl⟩,
    h.raw, h.realization, RealMap.exact_id m realization⟩

/-- Replacing the source component by the constant true map changes its value at
both Boolean inputs. The witnesses for the invariant values remain available. -/
theorem signed_invalid (m : Mode) (diagrams : Bool) :
    ¬ SignedMap.Valid { signedMap m with
      base := { collapse with source := fun _ => true } } diagrams :=
  fun h => wrong_source h.base

/-- A comparison between these two complete records. -/
def signedProjection (m : Mode) (diagrams : Bool) :
    signedRecord m diagrams (ℤ × ℤ) ⟶ signedRecord m diagrams ℤ :=
  ⟨signedMap m, signed_valid m diagrams⟩

/-- All three directed maps are noninjective even under the signed conventions. -/
theorem signed_noninjective (m : Mode) (diagrams : Bool) :
    let f := signedProjection m diagrams
    letI := (signedRecord m diagrams (ℤ × ℤ)).record.basic.data.ring
    letI := (signedRecord m diagrams ℤ).record.basic.data.ring
    ¬ Function.Injective f.val.base.source ∧
    ¬ Function.Injective f.val.base.objects.obj ∧
    ¬ Function.Injective (f.val.raw.coefficient : (ℤ × ℤ) → ℤ) :=
  noninjective m

/-- No inverse in the category can undo the source collapse. -/
theorem signed_not_iso (m : Mode) (diagrams : Bool) : ¬ IsIso (signedProjection m diagrams) := by
  intro h
  letI := h
  have e := congrArg (fun a : signedRecord m diagrams (ℤ × ℤ) ⟶
    signedRecord m diagrams (ℤ × ℤ) => a.val.base.source)
    (IsIso.hom_inv_id (signedProjection m diagrams))
  apply Bool.false_ne_true
  exact (congrFun e false).symm.trans (congrFun e true)

/-- The actual comparison has a unique table with both actions on context names. -/
theorem signed_recovered (m : Mode) (diagrams : Bool) :
    ∃! t : (SignedRecord.comparisons (signedRecord m diagrams (ℤ × ℤ))
      (signedRecord m diagrams ℤ)).Data,
      (SignedRecord.comparisons _ _).assemble t = signedProjection m diagrams := by
  let e := (SignedRecord.comparisons (signedRecord m diagrams (ℤ × ℤ))
    (signedRecord m diagrams ℤ)).assemble
  refine ⟨e.symm (signedProjection m diagrams), e.apply_symm_apply _, ?_⟩
  intro t h
  exact e.injective (h.trans (e.apply_symm_apply _).symm)

end SHIGURE.Reconstruction.Geometry.Examples
