import Mathlib.CategoryTheory.SingleObj
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeAllMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedPullbackFunctor

/-! # All original names and a nonidentity index under the actual localization maps -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedOriginalDiagrams PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open SheafPolynomialTwoThreeDescentExamples ActualModelExamples

/-- Use Boolean permutations to test whether coefficient change retains a nontrivial index arrow in
Theorem 8.6. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The sole object of the permutation groupoid supports the index loop in the Theorem 8.6 example.
-/
private abbrev star : Index := SingleObj.star _
/-- Let each permutation act trivially on the marked specification to isolate index transport in
Theorem 8.6. -/
private abbrev index := constantOriginalDiagramIndex markedSpec Index
/-- Use the constant specification of Definition 8.5 to take lawful independent diagrams over any
test scheme at the sole index. -/
private abbrev dataAt (T : Over (Spec (.of ℤ))) (_ : Index) :=
  IndependentLawfulObjects (P := fun _ : Index => markedSpec) T star
/-- Read each lawful diagram unchanged so the Theorem 8.6 example tests the original marks under
pullback. -/
private abbrev read (T : Over (Spec (.of ℤ))) (_ : Index) : dataAt T star → dataAt T star := id
/-- Build the indexed execution for Theorem 8.6 from the integral diagrams with identical shapes at
every index. -/
private abbrev rows := ofIndependentDiagrams (alignment := fun _ : Index => rfl) (read integral)
/-- Use the integral quadratic diagram as the comparison object of Definition 8.5 since its shape
imposes no path relations. -/
private abbrev object : Σ i : Index, dataAt integral i :=
  ⟨star, ⟨markedDiagram, fun r => nomatch r⟩⟩
/-- The Boolean transposition gives the Theorem 8.6 comparison a detectable index even when its
whole diagram map is identity. -/
private abbrev swap : star ⟶ star := Equiv.swap false true
/-- View either localization of the integral base over Spec ℤ for the coefficient test in Theorem
8.6. -/
private abbrev chartBase (i : Fin 2) : Over (Spec (.of ℤ)) := Over.mk (localMap i)

/-- Use each localization map over Spec ℤ to pull back the marked comparison in Theorem 8.6. -/
private def chartMap (i : Fin 2) : chartBase i ⟶ integral :=
  Over.homMk (localMap i) (Category.comp_id _)

/-- The same independently given whole diagram acts over a nonidentity
permutation in the original index, preserving each named column. -/
def originalAllMarksSwap :
    letI := independentLawfulGroupoid index integral
    object ⟶ object := by
  letI := independentLawfulGroupoid index integral
  let original := Comparison.refl (N := rows) (T := index.theory) object
  exact ⟨⟨swap, original.whole, original.vertex_base⟩,
    PreservesNamedPins.refl (N := rows) (T := index.theory)
      (marks := independentNamedPins index (read integral)) object⟩

/-- Apply the original pullback functor to the marked swap to test its index and named equations on
both charts in Theorem 8.6. -/
private abbrev compared (i : Fin 2) :=
  letI := independentLawfulGroupoid index integral
  letI := independentLawfulGroupoid index (chartBase i)
  (originalIndependentPullback index (chartMap i)).map originalAllMarksSwap

/-- The single generator in the Definition 8.5 example supplies both occurrences of the shared
parameter sort. -/
private abbrev loop : markedSpec.shape.Edge := ⟨(), (), ()⟩
/-- Select the loop's shared parameter at its source for the first localized pin equation of Theorem
8.6. -/
private abbrev sourceName : SharedSourceNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨loop, rfl⟩, ⟨.parameter, by rfl⟩⟩
/-- Select the loop's shared parameter at its target to test the second occurrence separately in
Theorem 8.6. -/
private abbrev targetName : SharedTargetNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨loop, rfl⟩, ⟨.parameter, by rfl⟩⟩
/-- Keep the block label at the unique fixed sort so Theorem 8.6 tests both signed identifications
individually. -/
private abbrev fixedName (b : markedSpec.FixedBlock) : FixedNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨b, rfl⟩, ()⟩
/-- Select the retained state section for the Theorem 8.6 coefficient test alongside the shared
parameter sort. -/
private abbrev parameterName : ParameterNames markedSpec markedSpec.shape rfl () := ⟨(), rfl⟩

/-- On both nonidentity localizations, the pulled original whole comparison
preserves the actual shared source and target, both separate signed fixed
names, and the actual state parameter section. -/
theorem markedLocalizations_namedEquations (i : Fin 2) :
    type_of% ((compared i).property 1 () (Sum.inl ⟨sourceName, rfl⟩)) ∧
    type_of% ((compared i).property 1 () (Sum.inr (Sum.inl ⟨targetName, rfl⟩))) ∧
    type_of% ((compared i).property 1 () (Sum.inr (Sum.inr (Sum.inl ⟨fixedName .positive, rfl⟩)))) ∧
    type_of% ((compared i).property 1 () (Sum.inr (Sum.inr (Sum.inl ⟨fixedName .negative, rfl⟩)))) ∧
    type_of% ((compared i).property 1 () (Sum.inr (Sum.inr (Sum.inr ⟨parameterName, rfl⟩)))) :=
  ⟨(compared i).property 1 () (Sum.inl ⟨sourceName, rfl⟩),
    (compared i).property 1 () (Sum.inr (Sum.inl ⟨targetName, rfl⟩)),
    (compared i).property 1 () (Sum.inr (Sum.inr (Sum.inl ⟨fixedName .positive, rfl⟩))),
    (compared i).property 1 () (Sum.inr (Sum.inr (Sum.inl ⟨fixedName .negative, rfl⟩))),
    (compared i).property 1 () (Sum.inr (Sum.inr (Sum.inr ⟨parameterName, rfl⟩)))⟩

/-- The whole pulled comparison retains the original nonidentity index. -/
theorem markedLocalizations_nonidentityIndex (i : Fin 2) : (compared i).val.index ≠ 𝟙 star := by
  change swap ≠ 𝟙 star
  intro h
  have value := congrArg (fun f : star ⟶ star => (show Equiv.Perm Bool from f) false) h
  change true = false at value
  cases value

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
