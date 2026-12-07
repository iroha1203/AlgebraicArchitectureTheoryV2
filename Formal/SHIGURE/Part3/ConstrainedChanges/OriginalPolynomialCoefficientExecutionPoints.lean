import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientExecution

/-! # Original labelled states along coefficient change on Execution -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- At every target test algebra, the coefficient leg on any original
Execution arrow gives the original labelled point map on the restricted algebra. -/
theorem originalPolynomialCoefficientExecution_points (D : SemanticDiagram P R)
    {v w : P.shape.Execution} (p : v ⟶ w)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    PolynomialIndexedPoints.map (R := S) K
        ((originalPolynomialExecutionDiagram P D ⋙ totalFunctor b.toRingHom).map p) =
      PolynomialIndexedPoints.map (R := R) K ((originalPolynomialExecutionDiagram P D).map p) :=
  totalFunctor_points b.toRingHom K ((originalPolynomialExecutionDiagram P D).map p)

end SHIGURE.ConstrainedChanges
end
