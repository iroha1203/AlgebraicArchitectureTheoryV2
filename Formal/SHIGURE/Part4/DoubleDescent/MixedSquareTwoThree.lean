import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareOverlap
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # A nonempty overlap of two principal opens for Example 10.5

## Implementation notes

Reuse the two localization maps of Proposition 7.9 as a Zariski cover
of the integral spectrum. An actual rational point supplies the
nonemptiness needed to distinguish the two locally constant sections.
-/

noncomputable section
namespace SHIGURE.MixedSquare.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying
open PolynomialRealizations.SheafPolynomialQuadraticExamples
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Marked.Examples

/-- D(2) and D(3) cover the integral spectrum by open immersions. -/
def opens : Scheme.OpenCover.{0} base :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2) localScheme localMap
    (by
      intro x
      have h : x ∈ Set.range (localMap 0).base ∪ Set.range (localMap 1).base := by
        rw [localMap_cover]
        trivial
      rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨0, y, hy⟩
      · exact ⟨1, y, hy⟩)
    (by
      intro i
      fin_cases i
      · change IsOpenImmersion (twoThreeLocalizationMap 2)
        unfold twoThreeLocalizationMap
        infer_instance
      · change IsOpenImmersion (twoThreeLocalizationMap 3)
        unfold twoThreeLocalizationMap
        infer_instance)

/-- The map from the rational spectrum factors through both opens via D(6). -/
def commonPoint : CoverOverlap opens (0 : Fin 2) (1 : Fin 2) :=
  let f : Spec (.of ℚ) ⟶ CoverOverlap opens (0 : Fin 2) (1 : Fin 2) :=
    rationalToOverlap ≫ pullback.lift overlapToTwo overlapToThree
      (overlapToTwo_triangle.trans overlapToThree_triangle.symm)
  f (show PrimeSpectrum ℚ from ⟨⊥, Ideal.isPrime_bot⟩)

/-- Both individual directions have descent data, but there are no global
identifications realizing the four specified edges on the shared sort. -/
theorem obstruction :
    (coeffCharts opens).Coherent ∧
    (overlap opens (0 : Fin 2) (1 : Fin 2) (Iso.refl _) (Iso.refl _)).Mixed ∧
    ¬ (overlap opens (0 : Fin 2) (1 : Fin 2) (Iso.refl _) (swap _)).Mixed ∧
    ∀ X : ZariskiSheaf base,
      IsEmpty ((overlap opens (0 : Fin 2) (1 : Fin 2) (Iso.refl _) (swap _)).Identifications
        ((Scheme.zariskiTopology.overMapPullback (Type 0)
          (pullback.fst (opens.f (0 : Fin 2)) (opens.f (1 : Fin 2)) ≫ opens.f (0 : Fin 2))).obj X)) :=
  ⟨coeffCharts_coherent _, consistent _ _ _, impossible _ _ _ commonPoint,
    no_global _ _ _ commonPoint⟩

end SHIGURE.MixedSquare.Example
