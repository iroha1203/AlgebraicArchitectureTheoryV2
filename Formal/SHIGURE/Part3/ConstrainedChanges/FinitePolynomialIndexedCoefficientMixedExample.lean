import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCoefficientModFourReduction
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # The original mixed comparison under a nonflat coefficient tower -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients

local instance mixedExampleGroupoid : Groupoid.{0} Bool := twoIndexGroupoid

local instance mixedIntegerDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex

local instance mixedModFourDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) spec shape (fun _ => rfl) originalIndex

local instance mixedModTwoDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ZMod 2)) :=
  indexedSemanticGroupoid (R := ZMod 2) spec shape (fun _ => rfl) originalIndex

local notation "coeff" => indexedSemanticCoefficientFunctor spec shape (fun _ => rfl) originalIndex

private theorem modFour_comp_modTwo :
    modFourToModTwo.comp (Algebra.ofId ℤ (ZMod 4)) = indexedMixedReduction :=
  Subsingleton.elim _ _

private theorem map_heq_of_functor_eq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (h : F = G) {x y : C} (f : x ⟶ y) :
    HEq (F.map f) (G.map f) := by
  cases h
  rfl

/-- Successive reductions of the actual false-to-true whole comparison
agree with its previously constructed direct reduction. -/
theorem mixedCoefficientTower_comparison :
    HEq ((coeff (Algebra.ofId ℤ (ZMod 4)) ⋙ coeff modFourToModTwo).map mixedNativeComparison)
      indexedReducedMixedComparison := by
  have tower : coeff (Algebra.ofId ℤ (ZMod 4)) ⋙ coeff modFourToModTwo =
      coeff indexedMixedReduction :=
    (indexedSemanticCoefficientFunctor_comp spec shape (fun _ => rfl) originalIndex
      (Algebra.ofId ℤ (ZMod 4)) modFourToModTwo).trans
      (congrArg (fun b : ℤ →ₐ[ℤ] ZMod 2 => coeff b) modFour_comp_modTwo)
  exact map_heq_of_functor_eq tower mixedNativeComparison

/-- The unit coefficient action fixes the same original nonidentity
comparison before performing either reduction. -/
theorem mixedCoefficientUnit_comparison :
    HEq ((coeff (AlgHom.id ℤ ℤ)).map mixedNativeComparison) mixedNativeComparison := by
  exact map_heq_of_functor_eq
    (indexedSemanticCoefficientFunctor_id spec shape (fun _ => rfl) originalIndex)
    mixedNativeComparison

/-- The reduced comparison has distinct original endpoints, since its
source and target retain the original translation indices. -/
theorem mixedCoefficientReduced_endpoints_ne :
    object spec indexedMixedReduction ⟨false, diagram false⟩ ≠
      object spec indexedMixedReduction ⟨true, diagram true⟩ := by
  intro eq
  exact Bool.noConfusion (congrArg Sigma.fst eq)

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample
