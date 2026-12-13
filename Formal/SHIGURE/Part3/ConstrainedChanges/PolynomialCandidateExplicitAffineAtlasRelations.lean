import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas

/-! # Each actual local named relation is supplied by its stored matrix residual -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

/-- Transport all mixed edges along equality of the vertex models to reuse the path relations of
Definition 8.5. -/
private theorem framedEdges_modelEq {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
    {M N : ∀ z, SheafPolynomialModel (Spec (.of R)) (P.theory z) (P.rank z) (P.degree z).toSheaf}
    (eq : M = N) (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1)) :
    framedAffineEdges P N (fun e => cast
      (congrArg (fun L => SheafPolynomialChange (P.interpretation e) (L e.1) (L e.2.1)) eq) (H e)) =
      framedAffineEdges P M H := by
  subst N
  rfl

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (A : ExplicitAffineAtlas P U) (r : U.I₀)

/-- Every local path has exactly the original decoded action, after the
primitive models are identified with the endpoints of the C2 transitions. -/
theorem nativePaths_eq :
    A.nativeDiagram.localPaths r = Paths.lift (framedAffineEdges P (A.decodedModel r)
      ((A.core r).edgeOn (A.carrier r) (A.frame r))) :=
  congrArg Paths.lift (framedEdges_modelEq P (funext (A.model_eq r))
    ((A.core r).edgeOn (A.carrier r) (A.frame r)))

/-- Matrix residuals read from these independent local charts establish
the named relations for the actual local C2 model action. -/
theorem nativeRelations : P.shape.RespectsRelations (A.nativeDiagram.localPaths r) :=
  (A.nativePaths_eq r).symm ▸ (A.core r).decodedPaths_respectsRelations (A.carrier r) (A.frame r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
