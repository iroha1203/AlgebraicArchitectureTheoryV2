import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedMonomials

/-! # Coefficient readout of a retained affine test

## Implementation notes

Work on the actual polynomials extracted in the given frames. The
ordered input equivalences of Construction 7.5 preserve the bounded
monomial indices, independently of the characteristic.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates


variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    {R : Type u} [CommRing R]

/-- Coefficient calculation for Lemma 8.4. The given polynomial renaming identifies the retained
coefficient by pulling its bounded monomial back along the input equivalence. -/
private theorem retainedCoefficient {I J : Type u} (e : I ≃ J) (d : ℕ)
    (p : MvPolynomial I R) (b : MvPolynomial J R) (same : rename e p = b)
    (ν : BoundedMonomial J d) :
    coeff ((supportedMonomialEquiv e d).symm ν).val p = coeff ν.val b := by
  subst b
  obtain ⟨μ, rfl⟩ := (supportedMonomialEquiv e d).surjective ν
  rw [Equiv.symm_apply_apply]
  change coeff μ.val p = coeff (Finsupp.equivMapDomain e μ.val) (rename e p)
  rw [Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain e e.injective]

/-- Total operation lemma for Theorem 8.6. Membership of the name and equality with the named reduct
identify the coefficient to copy into the selected array. -/
theorem retainedTotalEntry (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (B : NaturalStructure R (Selected.signature (U v)) (P.rank v ∘ Subtype.val))
    (h : B = A.restrict (Selected.names (U v)))
    (f : (P.signature v).Total) (hf : Declaration.total f ∈ (U v).declarations)
    (j : Fin (P.rank v ((P.signature v).totalArity f).output))
    (ν : BoundedMonomial _ ((P.degree v).total f)) :
    coeff ((supportedMonomialEquiv
      (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, hf⟩)
        ((P.degree v).total f)).symm ν).val (B.coefficients.total ⟨f, hf⟩ j) =
      coeff ν.val (A.coefficients.total f j) := by
  subst B
  exact retainedCoefficient (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, hf⟩)
    ((P.degree v).total f) _ _ (selectedTotal_rename_recover P U v A ⟨f, hf⟩ j) ν

/-- Quantity lemma for Theorem 8.6. For a retained quantity the named reduct equality identifies its
generic polynomial and hence every bounded entry. -/
theorem retainedQuantityEntry (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (B : NaturalStructure R (Selected.signature (U v)) (P.rank v ∘ Subtype.val))
    (h : B = A.restrict (Selected.names (U v)))
    (f : (P.signature v).Quantity) (hf : Declaration.quantity f ∈ (U v).declarations)
    (j : Fin (P.rank v ((P.signature v).quantityArity f).output))
    (ν : BoundedMonomial _ ((P.degree v).quantity f)) :
    coeff ((supportedMonomialEquiv
      (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, hf⟩)
        ((P.degree v).quantity f)).symm ν).val (B.coefficients.quantity ⟨f, hf⟩ j) =
      coeff ν.val (A.coefficients.quantity f j) := by
  subst B
  exact retainedCoefficient (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, hf⟩)
    ((P.degree v).quantity f) _ _ (selectedQuantity_rename_recover P U v A ⟨f, hf⟩ j) ν

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
