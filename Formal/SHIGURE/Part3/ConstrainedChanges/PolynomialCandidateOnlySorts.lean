import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafRelations

/-! # Proper sort-only contexts for the path test in Theorem 8.6

## Implementation notes

This context of Construction 7.5 keeps all state components and drops
all operations and Laws. It works for any supplied derivation trees.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

/-- Construction 7.5. A sort mentions no other declarations, so the
sorts alone give a closed set of names in each presentation. -/
def onlySorts (Q : PrimitivePresentation.{u}) : DeclarationContext Q where
  declarations := Set.range Declaration.sort
  closed kept := by
    obtain ⟨s, rfl⟩ := kept
    rw [Declaration.sort_dependencies]
    exact Set.empty_subset _

/-- Support test for Construction 7.5. Keeping all sorts accommodates any interpretation's sort map,
and omitting other declarations removes the translation obligations for primitives. -/
private theorem sortsSupported {A B : PrimitivePresentation.{u}}
    (i : Interpretation A.theory B.theory) :
    RepresentativeSupported i (onlySorts A) (onlySorts B) where
  sorts s _ := ⟨i.onSort s, rfl⟩
  operations op h := by cases op <;> obtain ⟨_, h⟩ := h <;> cases h
  relations _ h := by obtain ⟨_, h⟩ := h; cases h
  domains _ h := by obtain ⟨_, h⟩ := h; cases h
  total _ h := by obtain ⟨_, h⟩ := h; cases h
  quantity _ h := by obtain ⟨_, h⟩ := h; cases h
  partialDefined _ h := by obtain ⟨_, h⟩ := h; cases h
  definedPartial _ h := by obtain ⟨_, h⟩ := h; cases h
  preserves _ h := by obtain ⟨_, h⟩ := h; cases h

/-- Comparison test for Construction 7.5. In the sort-only context there are no retained primitive
names whose comparison derivations require support. -/
private theorem sortsComparison {A B : PrimitivePresentation.{u}}
    {i j : Interpretation A.theory B.theory} (w : ComparisonWitness i j) :
    ComparisonSupported w (onlySorts A) (onlySorts B) where
  operation op h := by cases op <;> obtain ⟨_, h⟩ := h <;> cases h
  relation _ h := by obtain ⟨_, h⟩ := h; cases h
  partialDomain _ h := by obtain ⟨_, h⟩ := h; cases h

/-- Construction 7.5. The original path representatives, units,
composites and both sides of all identifications have support in
the context retaining exactly the sorts at every vertex. -/
theorem onlySorts_closed {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (t : DiagramPathTrees P) :
    (diagramPathChoices P t).Closed
      (fun v => onlySorts (diagramPresentation P (show P.shape.Vertex from v))) where
  representative _ := sortsSupported _
  unit _ := sortsComparison _
  composition _ _ := sortsComparison _
  identificationLeft _ := sortsSupported _
  identificationRight _ := sortsSupported _
  identification _ := sortsComparison _

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
