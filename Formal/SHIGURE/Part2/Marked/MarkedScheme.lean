import Formal.SHIGURE.Part2.Marked.SchemeChartGluing

/-! # The glued marked scheme and its coefficient map

Construction 6.4 glues the actual quotient charts using their explicit
transition maps. The structural map is induced by their original ground-ring maps.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The scheme `M_{m,n}` of Theorem 6.5 is the actual glued scheme. -/
def markedScheme : Scheme.{u} := (markedGlueData P generators rank).glued

/-- Its canonical open affine chart maps. -/
def chartInclusion (I : ChartIndex (sig := sig) generators rank) :
    chartScheme P generators rank I ⟶ markedScheme P generators rank :=
  (markedGlueData P generators rank).ι I

/-- The glued coefficient map comes from the original chart coefficient maps. -/
def markedSchemeBase : markedScheme P generators rank ⟶ Spec (CommRingCat.of k) := by
  refine Multicoequalizer.desc (markedGlueData P generators rank).toGlueData.diagram _
    (chartBase P generators rank) ?_
  rintro ⟨I, J⟩
  exact (chartTransition_base P generators rank I J).symm.trans (Category.assoc _ _ _).symm

/-- Every affine chart map lies over the original coefficient spectrum. -/
theorem chartInclusion_base (I : ChartIndex (sig := sig) generators rank) :
    chartInclusion P generators rank I ≫ markedSchemeBase P generators rank =
      chartBase P generators rank I :=
  Multicoequalizer.π_desc _ _ _ _ _


end

end SHIGURE.RealizationFamilies.Marked
