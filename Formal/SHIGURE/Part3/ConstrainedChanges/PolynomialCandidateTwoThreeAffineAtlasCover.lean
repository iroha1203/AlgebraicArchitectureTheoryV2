import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The original D(2), D(3) cover presented by its literal affine rings -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples PolynomialRealizations.SheafPolynomialQuadraticExamples

/-- Choose two and three to present the integral cover by principal affine opens in the Proposition
7.9 example. -/
private def generator (i : Fin 2) : ℤ := if i = 0 then 2 else 3

/-- Use the difference of the two generators to show the principal opens cover the integral base in
the Proposition 7.9 example. -/
private theorem spans : Ideal.span (Set.range generator) = ⊤ := by
  have h₂ : (2 : ℤ) ∈ Ideal.span (Set.range generator) := Ideal.subset_span ⟨0, rfl⟩
  have h₃ : (3 : ℤ) ∈ Ideal.span (Set.range generator) := Ideal.subset_span ⟨1, rfl⟩
  apply (Ideal.eq_top_iff_one _).2
  exact (show (3 : ℤ) - 2 = 1 by decide) ▸ (Ideal.span (Set.range generator)).sub_mem h₃ h₂

/-- Both members are the original localization rings, with their original maps. -/
noncomputable def charts : base.AffineOpenCover := Scheme.affineOpenCoverOfSpanRangeEqTop generator spans

/-- Match the two presentations of the cover in the Proposition 7.9 example by comparing their
schemes and maps. -/
private theorem preCoverEq {X : Scheme} {I : Type} {M N : I → Scheme}
    {g : ∀ i, M i ⟶ X} {h : ∀ i, N i ⟶ X}
    (objects : M = N) (maps : ∀ i, HEq (g i) (h i)) :
    (⟨I, M, g⟩ : PreZeroHypercover X) = ⟨I, N, h⟩ := by
  subst N
  have same : g = h := funext (fun i => eq_of_heq (maps i))
  cases same
  rfl

/-- Lift equality of the underlying covering families to the fppf covers used for Proposition 7.9
descent. -/
private theorem coverEqOfPre {X : Scheme} {C D : FppfCover X}
    (h : C.toPreZeroHypercover = D.toPreZeroHypercover) : C = D := by
  cases C
  cases D
  cases h
  rfl

/-- Check the two localization spectra against the D(2) and D(3) chart schemes in the Proposition
7.9 example. -/
private theorem chartScheme_eq (i : Fin 2) : Spec (charts.X i) = localScheme i := by
  fin_cases i <;> rfl

/-- Match the localization morphisms with the given cover maps across equal sources in the
Proposition 7.9 example. -/
private theorem chartMap_heq (i : Fin 2) : HEq (charts.f i) (localMap i) := by
  fin_cases i <;> rfl

/-- This affine presentation has the same source schemes and the same
literal original morphisms as the established D(2), D(3) fppf cover. -/
theorem charts_cover_eq : affineAtlasCover charts = localCover :=
  coverEqOfPre (preCoverEq (I := Fin 2) (funext chartScheme_eq) chartMap_heq)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample
