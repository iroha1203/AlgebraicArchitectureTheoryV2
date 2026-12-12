import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests

/-! # Affine test entries in Theorem 8.6

## Implementation notes

Separate the two coefficient projections of the independent chart
from changes of signature and from the identification of monomials.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    {T : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left} (a : D.OriginalAffineTest q)
    (v : P.shape.Vertex)

/-- API for Lemma 8.4. The total entry of the original test of
Definition 8.5 is read in the actual chosen frame at the vertex. -/
theorem affineTest_total (f : (P.signature v).Total)
    (j : Fin (P.rank v ((P.signature v).totalArity f).output))
    (ν : BoundedMonomial (InputCoordinate (P.rank v) ((P.signature v).totalArity f).inputs)
      ((P.degree v).total f)) :
    (OriginalAffineTest.readout D a).coordinates (.inl ⟨v, .inl ⟨f, j, ν⟩⟩) =
      coeff ν.val ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v)
        (rank := P.rank v) (P.degree v) ((D.model v).pullback q) (a.frame v)).val.coefficients.total f j) :=
  rfl

/-- API for Lemma 8.4. The quantity entry of the original test of
Definition 8.5 is read in the actual chosen frame at the vertex. -/
theorem affineTest_quantity (f : (P.signature v).Quantity)
    (j : Fin (P.rank v ((P.signature v).quantityArity f).output))
    (ν : BoundedMonomial (InputCoordinate (P.rank v) ((P.signature v).quantityArity f).inputs)
      ((P.degree v).quantity f)) :
    (OriginalAffineTest.readout D a).coordinates (.inl ⟨v, .inr ⟨f, j, ν⟩⟩) =
      coeff ν.val ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v)
        (rank := P.rank v) (P.degree v) ((D.model v).pullback q) (a.frame v)).val.coefficients.quantity f j) :=
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
