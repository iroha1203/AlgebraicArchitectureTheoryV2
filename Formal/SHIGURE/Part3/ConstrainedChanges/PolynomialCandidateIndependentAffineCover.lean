import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramData

/-!
# A common affine frame cover of independent original diagram vertices

## Implementation notes

Index the finite family by the vertex and its original sort. All carriers then have frames on
the same affine member. Choosing a cover per vertex would add a refinement before the original
generator and fixed-reduct matrices could share a coefficient ring.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {X : Scheme.{u}}
    (P : PolynomialDiagramSpec k)

/-- Index each original carrier by its vertex and its sort. -/
private abbrev CarrierIndex := Σ z : P.shape.Vertex, (P.signature z).SortType

/-- The original diagram and each of its sort families are finite. -/
private instance finiteCarrierIndex : Finite (CarrierIndex P) := by
  letI : Finite P.shape.Vertex := P.shape.vertexFinite
  letI (z : P.shape.Vertex) : Finite (P.signature z).SortType := P.sortFinite z
  infer_instance

variable (M : ∀ z : P.shape.Vertex, SheafPolynomialModel X (P.theory z) (P.rank z) (P.degree z).toSheaf)

/-- The specified rank at the selected original carrier. -/
private abbrev rankAt (p : CarrierIndex P) := P.rank p.1 p.2
/-- Read the actual module of the indexed original carrier. -/
private abbrev carrierAt (p : CarrierIndex P) := (M p.1).str.carrier p.2

/-- The original model supplies the specified locally free rank. -/
private theorem carrierAt_rank (p : CarrierIndex P) :
    IsFiniteLocallyFreeOfRank (carrierAt P M p) (rankAt P p) :=
  (M p.1).carrierRank p.2

/-- Every independent family of original bounded vertices has one actual
affine open cover trivializing every prescribed vertex and sort at once. -/
noncomputable def independentAffineFrameCover : X.AffineOpenCover :=
  finiteFamilyAffineFrameCover (rankAt P) (carrierAt P M) (carrierAt_rank P M)

/-- The common cover supplies a frame on the corresponding independent
original pulled-back carrier at each vertex and sort. -/
noncomputable def independentAffineFrame (r : (independentAffineFrameCover P M).I₀)
    (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec ((independentAffineFrameCover P M).X r)) (P.rank z s) ≅
      ((M z).pullback ((independentAffineFrameCover P M).f r)).str.carrier s :=
  finiteFamilyAffineFrame (rankAt P) (carrierAt P M) (carrierAt_rank P M) r ⟨z, s⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
