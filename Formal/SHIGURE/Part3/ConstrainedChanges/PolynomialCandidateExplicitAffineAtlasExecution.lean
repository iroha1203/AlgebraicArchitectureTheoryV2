import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasRelations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # Original chart residuals give an effective whole Execution -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (A : ExplicitAffineAtlas P U)

/-- The overlap premise is only the original square for the actual decoded
mixed generators and the given vertex transitions. The local named laws
are derived from the stored chart matrices. -/
theorem nativeLaws
    (overlap : ∀ e : P.shape.Edge, PolynomialMixedCompatible
      (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
      (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf (affineAtlasCover U)
      (A.vertex e.1) (A.vertex e.2.1) (P.interpretation e) (fun r => A.edge r e)) :
    A.nativeDiagram.Laws :=
  A.nativeDiagram.lawsOfConditions overlap (A.nativeRelations)

variable (overlap : ∀ e : P.shape.Edge, PolynomialMixedCompatible
  (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
  (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf (affineAtlasCover U)
  (A.vertex e.1) (A.vertex e.2.1) (P.interpretation e) (fun r => A.edge r e))

/-- The local chart executions assemble into the whole original named
quotient by effective C2. No independently given global action is needed. -/
noncomputable def execution : P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  A.nativeDiagram.descendedDiagram (A.nativeLaws overlap)

/-- Use equality of the path functors and both relation proofs to identify the quotient diagrams in
Theorem 8.6. -/
private theorem descend_eq_of_paths {C : Type*} [Category* C] (S : FiniteDiagramPresentation)
    {F G : Paths S.Vertex ⥤ C} (same : F = G)
    (sourceLaw : S.RespectsRelations F) (targetLaw : S.RespectsRelations G) :
    S.descend F sourceLaw = S.descend G targetLaw := by
  subst G
  rfl

/-- The original effective counit recovers the entire locally decoded
Execution on each actual member of the covering family. -/
noncomputable def execution_chartIso (r : U.I₀) :
    A.execution overlap ⋙ nativePolynomialPullback (U.f r) ≅
      (A.core r).executionOn (A.carrier r) (A.frame r) :=
  A.nativeDiagram.nativeDiagramRecovery (A.nativeLaws overlap) r ≪≫
    eqToIso (descend_eq_of_paths P.shape (A.nativePaths_eq r) ((A.nativeLaws overlap).relation r)
      ((A.core r).decodedPaths_respectsRelations (A.carrier r) (A.frame r)))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
