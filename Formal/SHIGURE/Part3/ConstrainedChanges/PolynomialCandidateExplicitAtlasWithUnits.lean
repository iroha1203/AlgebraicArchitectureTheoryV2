import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitDeclaration
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas

/-! # The same actual atlas models in the presence of the finite unit declarations -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory MvPolynomial RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (units : Type u) [Finite units] (value : units → MvPolynomial P.Coordinate k)

/-- Reuse the same framed vertex models when extending an atlas by the finite unit declarations of
Definition 8.5. -/
private theorem unitFamily_modelOn (core : ExplicitChartCore P R)
    (carrier : ∀ (z : P.shape.Vertex) (_ : (P.signature z).SortType), (Spec (.of R)).Modules)
    (frame : ∀ z s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank z s) ≅ carrier z s)
    (z : P.shape.Vertex) :
    (ExplicitChartCore.withUnitFamily units value core).modelOn carrier frame z = core.modelOn carrier frame z :=
  rfl

variable {X : Scheme.{u}} {U : X.AffineOpenCover}

/-- The atlas with its declared unit family uses the very same actual
vertex transitions, frames and independently supplied chart arrays. -/
def ExplicitAffineAtlas.withUnitFamily (A : ExplicitAffineAtlas P U) :
    ExplicitAffineAtlas (P.withUnitFamily units value) U where
  core r := ExplicitChartCore.withUnitFamily units value (A.core r)
  vertex := A.vertex
  frame := A.frame
  model_eq r z := (unitFamily_modelOn units value (A.core r) (A.carrier r) (A.frame r) z).trans (A.model_eq r z)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
