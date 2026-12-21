import Formal.SHIGURE.Part7.ChangePathsCosts.LoopCoordinates

/-! # First cohomology and the vanishing obstruction (Example E.2)

## Implementation notes

Separate the two linear equivalences for a zero differential from their
application to the scoped cochains. The calculation retains the additive
class group of Chapter 11 and the specified obstruction in that group.
Its dimension and the admissibility test can then be compared on one frame.
-/

noncomputable section
universe u

namespace SHIGURE.LoopCohomology

open CategoryTheory SHIGURE.Ariadne SHIGURE.AdmissiblePathsCosts SHIGURE.SemanticChanges
open SHIGURE.Ariadne.AffineTower

variable (k : Type u) [Field k]

/-- Pass through the kernel and quotient when both adjacent differentials vanish in Example E.2. -/
private def quotientCoordinate {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] (D : B →ₗ[k] C) (d : A →ₗ[k] D.ker)
    (hD : D = 0) (hd : d = 0) : (D.ker ⧸ d.range) ≃ₗ[k] B :=
  (d.range.quotEquivOfEqBot (LinearMap.range_eq_bot.mpr hd)).trans
    (fullSpace k D.ker (LinearMap.ker_eq_top.mpr hD))

/-- Example E.2 computes the actual quotient in degree one as the coefficient field. -/
def firstCohomology : Classes k ≃ₗ[k] k :=
  (quotientCoordinate k (edgeD k) _ (edgeD_zero k) (cycleD_zero k)).trans (edgeCoordinate k)

/-- The same computation identifies the additive group in the classification of §11. -/
def additiveCohomology : layout.H1 ∅ (diagram k) ≃+ k :=
  (readClasses k).symm.trans (firstCohomology k).toAddEquiv

/-- The first cohomology of Example E.2 has dimension exactly one over every field. -/
theorem finrank_classes : Module.finrank k (Classes k) = 1 :=
  (firstCohomology k).finrank_eq.trans (Module.finrank_self k)

/-- Example E.2. Positive first cohomological dimension coexists with the accepted
identity, a stationary path on that realization, and a vanishing specified obstruction. -/
theorem positive_dimension_with_admissible_identity :
    0 < Module.finrank k (Classes k) ∧
    ActionData.Allowed (diagram k) layout ∅ (operation k id) ∧
    Nonempty (Between (𝟭 (ChangeGroupoid (Active (diagram k))))
      (identity_allowed k).target (identity_allowed k).target 0) ∧
    layout.obstruction ∅ (diagram k) (fixed_faces k) (coherent k) = 0 := by
  obtain ⟨x, _⟩ := stationary_exists k
  refine ⟨?_, identity_allowed k, ⟨x⟩, obstruction_zero k⟩
  rw [finrank_classes]
  exact Nat.zero_lt_one

end SHIGURE.LoopCohomology
