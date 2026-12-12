import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareIndexedInverses
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedInverseEquivalence

/-! # The comparison transport on evaluated expressions

## Implementation notes

Use the identity case of comparison invariance to reconstruct
the records, and the actual evaluation to transport them to
the end of an arbitrary comparison word.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)


local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentMarkedGroupoid J (readWithInverses decl)
variable (invariance : PreservesExtraTests J decl)

/-- The comparison invariant extra conditions of Definition 8.5
supply the hypothesis of the complete evaluation in Theorem 8.6. -/
def comparedEvaluation :
    letI := H
    FramedSyntax J decl ≌ (Σ i, WithInverses decl i) :=
  letI := H
  framedInverseEquivalence J decl (fun i A law _ => invariance.reframe J decl i A law)

/-- Theorem 8.6. Transporting the source family along the actual
whole comparison of a word gives the entire evaluated destination
family. The source atlas for computing the transfer is arbitrary. -/
theorem comparedEvaluation_map :
    letI := G
    letI := H
    let E := (comparedEvaluation J decl invariance).functor
    let R := readMarkedFunctor J (readWithInverses decl)
    ∀ {x y : FramedSyntax J decl} (m : x ⟶ y)
      (a : (E.obj x).2.1.val.FixedAtlas (decl (E.obj x).1)),
      compareIndexedInverses J decl invariance (R.map (E.map m)) a (E.obj x).2.2.val =
        (E.obj y).2.2.val := by
  letI := G
  letI := H
  intro E R x y m a
  exact (E.obj y).2.1.val.inverseFamily_unique _ _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
