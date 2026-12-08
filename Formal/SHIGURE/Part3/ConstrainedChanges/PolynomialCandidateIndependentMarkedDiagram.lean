import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentAffineCover
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedFrameComposition
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames

/-!
# Independently specified marked polynomial models and changes

## Implementation notes

Store each prescribed fixed reduct as its own whole isomorphism into the ambient vertex. Two
different names may refer to the same ambient carrier. Identifying their frames would identify
independent choices of the fixed isomorphisms. The separate edge-shared frames still express the
required identity condition along shared original sorts.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k]
    (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k)))

/-- An original sort is shared if it occurs as the source or the
interpreted target of an original named shared occurrence. -/
def IsOriginalSharedSort (z : P.shape.Vertex) (s : (P.signature z).SortType) : Prop :=
  (∃ p : SharedSourceNames P P.shape rfl z, sharedSourceSort P P.shape rfl z p = s) ∨
    (∃ p : SharedTargetNames P P.shape rfl z, sharedTargetSort P P.shape rfl z p = s)

/-- A shared-sort occurrence at an original edge contributes its source sort. -/
theorem isOriginalSharedSource (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) : IsOriginalSharedSort P e.1 s :=
  Or.inl ⟨⟨⟨e, rfl⟩, ⟨s, hs⟩⟩, rfl⟩

/-- A shared-sort occurrence contributes the interpreted target sort. -/
theorem isOriginalSharedTarget (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) : IsOriginalSharedSort P e.2.1 ((P.interpretation e).onSort s) :=
  Or.inr ⟨⟨⟨e, rfl⟩, ⟨s, hs⟩⟩, rfl⟩

/-- The prescribed fixed signature has no relation names. -/
theorem independentFixedRelEmpty (f : P.FixedBlock) : IsEmpty (P.fixedSignature f).emptyTheory.signature.Rel :=
  show IsEmpty (P.fixedSignature f).Rel from inferInstance

/-- The prescribed fixed signature has no partial operation names. -/
theorem independentFixedPartialEmpty (f : P.FixedBlock) : IsEmpty (P.fixedSignature f).emptyTheory.signature.Partial :=
  show IsEmpty (P.fixedSignature f).Partial from inferInstance

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The original vertex models, mixed generators, fixed identifications,
shared frames and parameters can all be specified on the base itself. -/
structure IndependentMarkedDiagram where
  model (z : P.shape.Vertex) : SheafPolynomialModel T.left (P.theory z) (P.rank z) (P.degree z).toSheaf
  edge (e : P.shape.Edge) : SheafPolynomialChange (P.interpretation e) (model e.1) (model e.2.1)
  fixedMark (f : P.FixedBlock) :
    SheafPolynomialEndpointIso ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (originalFixedSource P T f) (model (P.fixedVertex f))
  sharedFrame (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    IsOriginalSharedSort P z s → (Marked.freeModuleSheaf T.left (P.rank z s) ≅ (model z).str.carrier s)
  sharedComm (e : P.shape.Edge) (s : (P.signature e.1).SortType) (hs : s ∈ P.sharedSorts e) :
    (sharedFrame e.1 s (isOriginalSharedSource P e s hs)).hom ≫ (edge e).onSort s =
      (rankFrame (P.sharedRanks e s hs)
        (sharedFrame e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs))).hom
  parameter (p : P.Parameter) : Marked.freeModuleSheaf T.left 1 ⟶
    (model (P.parameterVertex p)).str.carrier (P.parameterSort p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
