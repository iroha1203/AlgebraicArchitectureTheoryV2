import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCoefficientModFourReduction
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # The original mixed comparison under a nonflat coefficient tower -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients

/-- Choose a two-object groupoid for the translation indices in Definition 8.5 to test base change
on a mixed comparison. -/
local instance mixedExampleGroupoid : Groupoid.{0} Bool := twoIndexGroupoid

/-- Equip the integral diagrams of Definition 8.5 with the original index action so the mixed
comparison can undergo base change. -/
local instance mixedIntegerDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape (fun _ => rfl) originalIndex

/-- Use the same shape and index action over ℤ/4 to form the intermediate comparison in the tower
testing Theorem 8.6. -/
local instance mixedModFourDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) spec shape (fun _ => rfl) originalIndex

/-- Use the original index action over ℤ/2 to compare the direct and iterated images in Theorem 8.6.
-/
local instance mixedModTwoDiagrams : Groupoid (IndexedSemanticDiagram spec (R := ZMod 2)) :=
  indexedSemanticGroupoid (R := ZMod 2) spec shape (fun _ => rfl) originalIndex

local notation "coeff" => indexedSemanticCoefficientFunctor spec shape (fun _ => rfl) originalIndex

/-- Uniqueness of the ℤ-algebra map to ℤ/2 identifies the composite reduction used in the tower test
for Theorem 8.6. -/
private theorem modFour_comp_modTwo :
    modFourToModTwo.comp (Algebra.ofId ℤ (ZMod 4)) = indexedMixedReduction :=
  Subsingleton.elim _ _

/-- Given equality of the coefficient functors in Theorem 8.6, compare their images of one arrow
even when endpoint types differ. -/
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
