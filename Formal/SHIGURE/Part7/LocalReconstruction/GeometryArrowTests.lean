import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryInvariants
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawIdentity

/-! # Separating tests for comparisons of geometry records (Example 22.2b)

## Implementation notes

Vary a source map, a context arrow or a relation polynomial at fixed
carrier types. For invariants we additionally test that one identification
must work simultaneously at both objects.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples

/-- Natural observable graphs cannot substitute for functoriality on actual context arrows. -/
theorem contextMap_pair :
    (ContextMap.identity (context ℤ)).Preserves id ∧
      ¬ ContextMap.Preserves (s := context ℤ) (t := context ℤ)
        ⟨⟨id, fun _ => false⟩, fun _ => RingEquiv.refl ℤ⟩ id :=
  ⟨ContextMap.preserves_id _, fun h => wrong_arrow h.functor⟩

/-- The whole comparison can fail solely at the selected source. -/
theorem components_pair (m : Mode) :
    (comparison m (RingHom.id ℤ)).Valid ∧
      ¬ Components.Valid { comparison m (RingHom.id ℤ) with
        base := { collapse with source := fun _ => true } } :=
  ⟨comparison_valid _ _, fun h => wrong_source h.base⟩

/-- With the transport convention, changing a single generator changes the test result. -/
theorem fixed_pair :
    RawMap.Fixed (OnArrows.identity _) (raw ℤ) (raw ℤ) (RingHom.id ℤ) ∧
      ¬ RawMap.Fixed (OnArrows.identity _) (raw ℤ)
        { raw ℤ with relation := fun _ _ => 0 } (RingHom.id ℤ) := by
  let f := OnArrows.identity (names ℤ).Arrow
  let b := RingHom.id ℤ
  have eq : ∀ e, RawMap.fixed f b e = chartMap .fixed b :=
    fun _ => RawMap.fixed_ext rfl
  constructor
  · refine ⟨rfl, (RawMap.fixed_iff (f := f) (p := raw ℤ) (q := raw ℤ) b rfl).mp ?_⟩
    rw [eq]
    exact chartMap_valid _ _
  · rintro ⟨e, he⟩
    apply lost_generator .fixed
    rw [← eq e]
    exact (RawMap.fixed_iff b e).mpr he

/-- Testing the same candidate at both tags is essential to witness existence. -/
theorem witness_pair :
    Nonempty (LawMap.Witness (LawMap.identity laws) id quantities quantities) ∧
      ¬ Nonempty (LawMap.Witness (LawMap.identity laws) id
        { quantities with value := fun _ x => some x.2 } quantities) := by
  refine ⟨⟨LawMap.Witness.identity _⟩, ?_⟩
  rintro ⟨w⟩
  exact LawMap.Witness.collapse_impossible ⟨w.identify (), fun b => w.value () (marked true false, b)⟩

end SHIGURE.Reconstruction.Geometry.Examples
