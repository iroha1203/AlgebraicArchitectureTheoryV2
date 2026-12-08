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

/-- Full faithfulness lifts the actual comparison counit to a whole model
isomorphism onto the original independent global vertex. -/
noncomputable def affineC2ModelIso (z : P.shape.Vertex) : A.affineC2Model z ≅ A.model z :=
  (fppfPolynomialComparison_fullyFaithful (P.theory z) (P.rank z) (P.degree z).toSheaf
    A.affineFppfCover).preimageIso
    (polynomialDescendedComparisonIso (P.equation z) (P.rank z) (P.degree z).toSheaf
      A.affineFppfCover (A.affineVertexDatum z))

/-- The whole comparison uses the literal original C2 local carrier counit
on each member of the selected cover. -/
theorem affineC2ModelIso_onSort (z : P.shape.Vertex) (r : A.affineFppfCover.I₀)
    (s : (P.signature z).SortType) :
    ((A.affineC2ModelIso z).hom.pullback (A.affineFppfCover.f r)).onSort s =
      (polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
        A.affineFppfCover (A.affineVertexDatum z) r s).hom := by
  let c := polynomialDescendedComparisonIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    A.affineFppfCover (A.affineVertexDatum z)
  have recovers : (A.affineC2ModelIso z).hom.pullback (A.affineFppfCover.f r) = c.hom.hom r :=
    polynomialComparisonPreimage_recovers (P.theory z) (P.rank z) (P.degree z).toSheaf
      A.affineFppfCover c.hom r
  exact (congrArg (fun h => h.onSort s) recovers).trans
    (polynomialDescendedComparisonIso_onSort (P.equation z) (P.rank z) (P.degree z).toSheaf
      A.affineFppfCover (A.affineVertexDatum z) r s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
