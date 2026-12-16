import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveComparison

/-! # Sheaf comparisons with varying signatures in Theorem 10.6

The index can run through the declaration contexts of the cover or
through their pair intersections. The same coefficient cover is
used across those different signatures.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory Copying Transition.Family
universe w u
variable {I : Type w} {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  (σ : I → Signature.{u})

/-- Coefficient descent simultaneously at all context patches. -/
theorem chart_equiv :
    (chart (fun i => source C (σ i)) (fun i => target C (σ i))
      (fun i => valid C (σ i)) (fun i => compare C (σ i))).IsEquivalence :=
  chart_isEquivalence _ _ _ _ (fun i => compare_isEquivalence C (σ i))

/-- The comparison on context overlaps before imposing any equations. -/
def overlapComparison :=
  overlap (fun i => source C (σ i)) (fun i => target C (σ i))
    (fun i => compare C (σ i) ⋙ (valid C (σ i)).ι)

/-- Recover every sheaf structure map in the simultaneous overlap comparison. -/
theorem overlap_fullyFaithful :
    (overlapComparison C σ).Full ∧ (overlapComparison C σ).Faithful :=
  Transition.Family.overlap_fullyFaithful _ _ _ (fun i => compare_fullyFaithful C (σ i))

end SHIGURE.SheafCover.Nerve
