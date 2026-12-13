import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapEquiv
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedIdentificationCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentVertexC2

/-! # Effective descent of each explicit named fixed mark -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (f : P.FixedBlock)

/-- Use the declared fixed names to type the local endpoint isomorphisms for the affine descent of
Theorem 8.6. -/
private abbrev fixedInclusion (f : P.FixedBlock) :=
  (P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))

/-- Decode the named fixed matrices on the actual chart and its original
prescribed fixed source, before generating any global mark. -/
noncomputable def affineNamedFixedLocal (r : A.affineFppfCover.I₀) :
    SheafPolynomialEndpointIso (fixedInclusion f)
      ((originalFixedSource P T f).pullback (A.affineFppfCover.f r))
      (A.affinePulledModel (A.affineChart r) (P.fixedVertex f)) :=
  (A.affineFixedIdentificationEquiv (A.affineChart r) f).symm
    (A.affineFixedIdentificationMatrices (A.affineChart r) f)

/-- The same local mark is obtained by the independent source readout and
by reconstruction from its preserving full forward and inverse matrices. -/
theorem affineNamedFixedLocal_eq (r : A.affineFppfCover.I₀) :
    A.affineNamedFixedLocal f r = A.affineFixedMark (A.affineChart r) f :=
  A.affineFixedIdentification_recovers (A.affineChart r) f

/-- This is the actual compatible local endpoint datum, assembled from the
named affine chart decoder at every original cover member. -/
noncomputable def affineNamedFixedDatum :
    ActualCoverEndpoint (fixedInclusion f) A.affineFppfCover (originalFixedSource P T f)
      (A.model (P.fixedVertex f)) := by
  let read := actualCoverEndpointEquiv (A := originalFixedSource P T f)
    (B := A.model (P.fixedVertex f)) (fixedInclusion f) A.affineFppfCover (A.fixedMark f)
  have same : A.affineNamedFixedLocal f = read.val :=
    funext (A.affineNamedFixedLocal_eq f)
  exact ⟨A.affineNamedFixedLocal f, same.symm ▸ read.property⟩

/-- The actual global fixed identification is recovered by effective fppf
descent of the decoded named affine mark family. -/
noncomputable def affineNamedFixedDescended :
    SheafPolynomialEndpointIso (fixedInclusion f) (originalFixedSource P T f)
      (A.model (P.fixedVertex f)) :=
  (actualCoverEndpointEquiv (fixedInclusion f) A.affineFppfCover).symm
    (A.affineNamedFixedDatum f)

/-- Fppf reconstruction returns the original whole fixed mark,
with both arrows and all its primitive preservation. -/
theorem affineNamedFixedDescended_eq :
    A.affineNamedFixedDescended f = A.fixedMark f := by
  let E := actualCoverEndpointEquiv (A := originalFixedSource P T f)
    (B := A.model (P.fixedVertex f)) (fixedInclusion f) A.affineFppfCover
  have same : A.affineNamedFixedDatum f = E (A.fixedMark f) :=
    Subtype.ext (funext (A.affineNamedFixedLocal_eq f))
  exact (congrArg E.symm same).trans (E.symm_apply_apply (A.fixedMark f))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
