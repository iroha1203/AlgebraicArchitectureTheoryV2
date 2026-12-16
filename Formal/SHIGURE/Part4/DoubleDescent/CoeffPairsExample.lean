import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsFunctor
import Formal.SHIGURE.Part2.Schemes.Effective.IndependentExamples

/-! # Two independent rational charts in Definition 10.2 -/

noncomputable section
namespace SHIGURE.CoeffPairs.Example
open CategoryTheory SchemeDescent SchemeDescent.EffectiveExamples

/-- The rank-one and rank-two rational charts on the actual double overlaps. -/
def charts : Data quasiCoherentModulesPseudofunctor rationalAffineCover.cover.f :=
  restrict independentRationalDatum

/-- The same chartwise zero maps regarded only on actual pairs. -/
def zeroEnd : charts ⟶ charts := restrictMap independentZeroEnd

/-- Passing to actual pairs does not identify the identity and zero maps.
The zero map is idempotent at every chart. -/
theorem distinct : (𝟙 charts : charts ⟶ charts) ≠ zeroEnd ∧ zeroEnd ≫ zeroEnd = zeroEnd := by
  constructor
  · intro e
    apply independentRationalDatum_distinguishes_maps
    apply CategoryTheory.Pseudofunctor.DescentData.hom_ext
    intro i
    exact congrArg (fun m : charts ⟶ charts => m.hom.hom i) e
  · apply hom_ext
    intro i
    let T := affineTildeFunctor (CommRingCat.of ℚ)
    let V := independentChartModule i
    change T.map (0 : V ⟶ V) ≫ T.map (0 : V ⟶ V) = T.map (0 : V ⟶ V)
    rw [← T.map_comp, Limits.zero_comp]

/-- A genuine noninvertible map survives beside an invertible one. -/
theorem contrast : IsIso (𝟙 charts) ∧ ¬ IsIso zeroEnd := by
  refine ⟨inferInstance, fun h => distinct.1 ?_⟩
  apply (cancel_mono zeroEnd).mp
  rw [Category.id_comp, distinct.2]

end SHIGURE.CoeffPairs.Example
