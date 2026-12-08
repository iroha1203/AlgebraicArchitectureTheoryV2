import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore

/-! # Actual affine chart cores with original C2 vertex transitions -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {X : Scheme.{u}}

/-- The affine atlas keeps its actual chart arrows as an fppf cover. -/
noncomputable def affineAtlasCover (U : X.AffineOpenCover) : FppfCover.{u,u} X :=
  U.openCover.changeProp (fun r => by
    letI : IsOpenImmersion (U.openCover.f r) := U.openCover.map_prop r
    exact ⟨inferInstanceAs (Flat (U.openCover.f r)), inferInstanceAs (LocallyOfFinitePresentation (U.openCover.f r))⟩)

/-- Independent affine chart cores and framed vertex descent data.
`model_eq` identifies the decoded primitive operations with the local
models used by the given C2 transitions. Every mixed edge and every named
relation will be read from the chart cores.

## Implementation notes

The vertex datum retains the existing C2 models and their primitive-preserving
transition cocycle. One could instead index the transitions by the decoded
models from the start. Keeping the existing datum and aligning it with
`model_eq` lets the construction reuse C2 effectivity and its counit directly,
without transporting the transition cocycle to a new dependent record. -/
structure ExplicitAffineAtlas {k : Type u} [CommRing k]
    (P : PolynomialDiagramSpec k) (U : X.AffineOpenCover) where
  core (r : U.I₀) : ExplicitChartCore P (U.X r)
  vertex (z : P.shape.Vertex) :
    FppfPolynomialDescentData (P.theory z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
  frame (r : U.I₀) (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec (U.X r)) (P.rank z s) ≅ ((vertex z).obj r).str.carrier s
  model_eq (r : U.I₀) (z : P.shape.Vertex) :
    (core r).modelOn (fun v s => ((vertex v).obj r).str.carrier s) (frame r) z = (vertex z).obj r

namespace ExplicitAffineAtlas

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {U : X.AffineOpenCover} (A : ExplicitAffineAtlas P U) (r : U.I₀)

/-- At a chart the frames act on the actual C2 vertex carriers. -/
noncomputable abbrev carrier (z : P.shape.Vertex) (s : (P.signature z).SortType) :=
  ((A.vertex z).obj r).str.carrier s

/-- The same family of reconstructed local vertices, before aligning the
operations with the endpoints of the C2 transitions. -/
noncomputable abbrev decodedModel := (A.core r).modelOn (A.carrier r) (A.frame r)

/-- The original local mixed generator is decoded from the two actual
framed endpoints and the stored generator array, for arbitrary H. -/
noncomputable def edge (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) ((A.vertex e.1).obj r) ((A.vertex e.2.1).obj r) :=
  cast (congrArg (fun M => SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (funext (A.model_eq r))) ((A.core r).edgeOn (A.carrier r) (A.frame r) e)

/-- The original local diagram uses the given vertex transitions and the
generators decoded on its actual affine pieces. -/
noncomputable def nativeDiagram : PolynomialCandidateLocalDiagram P (affineAtlasCover U) where
  vertex := A.vertex
  edge e r := A.edge r e

end ExplicitAffineAtlas
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
