import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorAugment
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# The quasi-isomorphism criterion in Theorem 12.9

Implementation notes. Extension by zero sends degree n to degree −n.
Use the same extension on the morphism and on both objects, so the
criterion concerns the comparison itself in integer degrees.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X M Z : ModuleCat.{u} R}
  (P : ProjectiveResolution X) (e : (tensorLeft X).obj M ≅ Z)

/-- The cochain map to the ordinary tensor product in Theorem 12.9. -/
def coaugment := extendMap (augment P e) ComplexShape.embeddingDownNat

/-- In negative degrees, being an isomorphism on cohomology is equivalent
to vanishing of the corresponding Tor group in (12.4). -/
theorem augment_at_succ (n : ℕ) :
    QuasiIsoAt (augment P e) (n+1) ↔ Limits.IsZero (tor X M (n+1)) := by
  rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj Z n),
    exactAt_iff_isZero_homology, (torIso P M (n+1)).isZero_iff]

/-- Criterion for the actual comparison with the classical object. -/
theorem coaugment_iff :
    QuasiIso (coaugment P e) ↔ ∀ n : ℕ, Limits.IsZero (tor X M (n+1)) := by
  rw [coaugment, quasiIso_extendMap_iff, quasiIso_iff]
  constructor
  · exact fun h n => (augment_at_succ P e n).mp (h (n+1))
  · rintro h (_ | n)
    · exact augment_at_zero P e
    · exact (augment_at_succ P e n).mpr (h n)

end SHIGURE.DerivedTensor
