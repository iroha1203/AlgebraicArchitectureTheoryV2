import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPins
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartBasisComparisons

/-! # Actual pin maps in the complete original framed comparison -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies

/-- Each local original pin equation is reflected by the full matrix
equation in its actual frames, over the section ring of any scheme.
A retained parameter uses a single column and a fixed pin uses all columns. -/
theorem originalComparisonPin_eq_iff_matrix {X : Scheme.{u}}
    {A B : X.Modules} {l m n : ℕ}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X n ≅ B)
    (H : A ⟶ B) (p : Marked.freeModuleSheaf X l ⟶ A)
    (q : Marked.freeModuleSheaf X l ⟶ B) :
    p ≫ H = q ↔
      freeChartLinearMapMatrixEquiv a b H * freeChartLinearMapMatrixEquiv (Iso.refl _) a p =
        freeChartLinearMapMatrixEquiv (Iso.refl _) b q := by
  let pinFrame := Iso.refl (Marked.freeModuleSheaf X l)
  let read := freeChartLinearMapMatrixEquiv pinFrame b
  have comp := polynomialCandidateFramedMap_comp pinFrame a b p H
  change p ≫ H = q ↔ _ = read q
  rw [← comp]
  exact read.injective.eq_iff.symm

/-- The endpoint term and its original pin equalities are the same
equations after applying the two actual counits and the shared source frame. -/
theorem originalComparisonPin_normalize {C : Type*} [Category C]
    {U U' A B A' B' : C}
    (sourceFrame : U ≅ U') (a : A ≅ A') (b : B ≅ B')
    (p : U ⟶ A) (q : U ⟶ B) (H : A' ⟶ B')
    (p' : U' ⟶ A') (q' : U' ⟶ B')
    (readP : sourceFrame.inv ≫ p ≫ a.hom = p')
    (readQ : sourceFrame.inv ≫ q ≫ b.hom = q') :
    (p ≫ a.hom) ≫ H = q ≫ b.hom ↔ p' ≫ H = q' := by
  rw [← readP, ← readQ]
  simpa only [Category.assoc] using
    ((cancel_epi sourceFrame.inv).symm :
      p ≫ a.hom ≫ H = q ≫ b.hom ↔
        sourceFrame.inv ≫ (p ≫ a.hom ≫ H) = sourceFrame.inv ≫ (q ≫ b.hom))

end SHIGURE.ConstrainedChanges
