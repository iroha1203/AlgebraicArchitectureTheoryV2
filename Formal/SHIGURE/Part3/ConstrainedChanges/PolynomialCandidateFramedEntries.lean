import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalWords

/-! # The coefficient data determined by the local grammar

## Implementation notes

Separate the C2 gluing data from all entries read from
expressions. No primitive or generator array, fixed matrix
or additional inverse is a parameter of this gluing datum.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}

/-- Theorem 8.6. Retain the original framed C2 transition
data while replacing each chart by its finite expressions. -/
structure FramedTransitions (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) where
  /-- The locally free presentation uses any affine open cover. -/
  U : Scheme.AffineOpenCover.{u,u} T.left
  /-- The given descent data of Proposition 7.9. -/
  vertex (z : P.shape.Vertex) :
    FppfPolynomialDescentData (P.theory z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
  /-- The frame in which the scalar entries must be read. -/
  frame (r : U.I₀) (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec (U.X r)) (P.rank z s) ≅ ((vertex z).obj r).str.carrier s

/-- Theorem 8.6. The overlap data used by the given chart arrays. -/
def transitions (C : MarkedAffineCandidate P T) : FramedTransitions P T :=
  ⟨C.U, C.D.vertex, C.D.frame⟩

/-- Definition 8.5. An array prior to checking its equations. -/
abbrev RawLocalEntries (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] :=
  P.RawData R × (P.UnitName → R) × (∀ f, PolynomialBasisFamily R (P.fixedRank f))

/-- Definition 8.5. All the original entries, with no choice of
proof for the equations attached to any of them. -/
def localEntries (C : MarkedAffineCandidate P T)
    {decl : OriginalExtraCoordinates P T} (t : C.Records decl) (r : C.U.I₀) :
    RawLocalEntries P (C.U.X r) :=
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  ⟨(C.D.core r).data, (t r).val.inverse, fun f => (C.arrays r f).matrices⟩

/-- The normal form of Definition 8.5 retains every scalar in
its given frame, along with the data for comparing charts. -/
abbrev FramedEntries (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) :=
  Σ d : FramedTransitions P T, ∀ r, RawLocalEntries P (d.U.X r)

/-- Theorem 8.6. Read the normal form of the candidate itself. -/
def recordedEntries (decl : OriginalExtraCoordinates P T)
    (X : Σ C : MarkedAffineCandidate P T, C.Records decl) : FramedEntries P T :=
  ⟨transitions X.1, localEntries X.1 X.2⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
