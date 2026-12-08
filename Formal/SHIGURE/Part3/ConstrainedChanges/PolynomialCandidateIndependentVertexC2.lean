import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent

/-! # The literal C2 model recovers each independently specified vertex -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- The chosen affine open cover gives the fppf family of the same
chart maps on which the original models and marks were read. -/
noncomputable def affineFppfCover : FppfCover.{u,u} T.left :=
  A.affineCover.openCover.changeProp (fun r => by
    letI : IsOpenImmersion (A.affineCover.openCover.f r) := A.affineCover.openCover.map_prop r
    exact ⟨inferInstanceAs (Flat (A.affineCover.openCover.f r)),
      inferInstanceAs (LocallyOfFinitePresentation (A.affineCover.openCover.f r))⟩)

/-- The independent original global vertex determines the canonical local
descent data on this exact simultaneous cover. -/
noncomputable def affineVertexDatum (z : P.shape.Vertex) :
    FppfPolynomialDescentData (P.theory z) (P.rank z) (P.degree z).toSheaf A.affineFppfCover :=
  (fppfPolynomialComparison (P.theory z) (P.rank z) (P.degree z).toSheaf A.affineFppfCover).obj (A.model z)

/-- The actual C2 global vertex, applied to the canonical datum just read
from that independent original vertex. -/
noncomputable abbrev affineC2Model (z : P.shape.Vertex) :=
  polynomialDescendedModel (P.equation z) (P.rank z) (P.degree z).toSheaf A.affineFppfCover (A.affineVertexDatum z)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
