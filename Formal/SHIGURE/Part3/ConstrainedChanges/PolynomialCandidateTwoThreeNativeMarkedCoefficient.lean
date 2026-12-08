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

private abbrev Index := SingleObj (Equiv.Perm Bool)
private abbrev star : Index := SingleObj.star _
private abbrev index := constantOriginalDiagramIndex markedSpec Index
private abbrev dataAt (T : Over (Spec (.of ℤ))) (_ : Index) :=
  IndependentLawfulObjects (P := fun _ : Index => markedSpec) T star
private abbrev read (T : Over (Spec (.of ℤ))) (_ : Index) : dataAt T star → dataAt T star := id
private abbrev rows := ofIndependentDiagrams (alignment := fun _ : Index => rfl) (read integral)
private abbrev object : Σ i : Index, dataAt integral i :=
  ⟨star, ⟨markedDiagram, fun r => nomatch r⟩⟩
private abbrev swap : star ⟶ star := Equiv.swap false true
private abbrev chartBase (i : Fin 2) : Over (Spec (.of ℤ)) := Over.mk (localMap i)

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

private abbrev compared (i : Fin 2) :=
  letI := independentLawfulGroupoid index integral
  letI := independentLawfulGroupoid index (chartBase i)
  (originalIndependentPullback index (chartMap i)).map originalAllMarksSwap

private abbrev loop : markedSpec.shape.Edge := ⟨(), (), ()⟩
private abbrev sourceName : SharedSourceNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨loop, rfl⟩, ⟨.parameter, by rfl⟩⟩
private abbrev targetName : SharedTargetNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨loop, rfl⟩, ⟨.parameter, by rfl⟩⟩
private abbrev fixedName (b : markedSpec.FixedBlock) : FixedNames markedSpec markedSpec.shape rfl () :=
  ⟨⟨b, rfl⟩, ()⟩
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
