import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Full supports for the affine test of Theorem 8.6

## Implementation notes

The full declaration sets of Construction 7.5 retain the specified
trees, as well as every extra coordinate of Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates


/-- Support lemma for Construction 7.5. The full target contains both derivation trees of each
retained comparison, whatever the source context. -/
private theorem fullSupportsComparison {A B : PrimitivePresentation.{u}}
    {i j : Interpretation A.theory B.theory} (w : ComparisonWitness i j)
    (V : DeclarationContext A) : ComparisonSupported w V (full B) where
  operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- Construction 7.5. Test the full case with the supplied original
trees of all units, compositions and identifications. -/
theorem allNames_closed (t : DiagramPathTrees P) :
    (diagramPathChoices P t).Closed
      (fun v => full (diagramPresentation P (show P.shape.Vertex from v))) where
  representative _ := representativeSupported_full _ _
  unit _ := fullSupportsComparison _ _
  composition _ _ := fullSupportsComparison _ _
  identificationLeft _ := representativeSupported_full _ _
  identificationRight _ := representativeSupported_full _ _
  identification _ := fullSupportsComparison _ _

/-- Definition 8.5. In the full declaration family every index of
the coefficient array is available, including both matrix endpoints. -/
theorem allNames_retained (c : P.Coordinate) :
    c ∈ retainedDiagramCoordinates P (fun v => full (diagramPresentation P v)) := by
  rcases c with ⟨v, (⟨f, j, ν⟩ | ⟨q, j, ν⟩)⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)
  · exact True.intro
  · exact True.intro
  · exact ⟨True.intro, True.intro⟩
  · exact True.intro

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
