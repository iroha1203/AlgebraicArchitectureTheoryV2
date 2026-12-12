import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeCounitPins
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedDiagramMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionRecovery

/-! # The action of the whole comparison on module columns

## Implementation notes

In Theorem 8.6 every named comparison condition must be checked
using the component of the very same diagram isomorphism. Read
that component from Proposition 7.9 before specializing the column.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise PolynomialCandidateNativePins
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- For Theorem 8.6, this comparison lemma recovers the action on an
arbitrary module column from the original cover and its chart frames. -/
theorem regluedDiagram_map (z : P.shape.Vertex) (s : (P.signature z).SortType) {M : T.left.Modules}
    (p : M ⟶ ((A.regluedDiagram law U tests).model z).str.carrier s) :
    map M ((A.regluedDiagram_executionIso law U tests).hom.app
      ((Quotient.functor P.shape.NamedRelation).obj z)) ⟨s, p⟩ =
        ⟨s, p ≫ (A.actualHomAtlas_modelIso (affineAtlasCover U) z).hom.onSort s⟩ := by
  have h : (A.regluedDiagram_executionIso law U tests).app
      ((Quotient.functor P.shape.NamedRelation).obj z) =
      boundedNativeCounit (U := polynomialCandidateVertexTheory P z)
        (A.actualHomAtlas_modelIso (affineAtlasCover U) z) :=
    A.actualHomAtlas_pathsIso_app (affineAtlasCover U) law z
  have hv := congrArg Iso.hom h
  change (A.regluedDiagram_executionIso law U tests).hom.app
    ((Quotient.functor P.shape.NamedRelation).obj z) = _ at hv
  rw [hv]
  exact boundedNativeCounit_map (S := polynomialCandidateVertexTheory P z)
    (A.actualHomAtlas_modelIso (affineAtlasCover U) z) s p

/-- This fixed-name comparison in Theorem 8.6 retains each individual
identification of Definition 8.5 on its own source sort. -/
theorem regluedDiagram_fixedColumn (b : P.FixedBlock) (s : (P.fixedSignature b).SortType) :
    (((A.regluedDiagram law U tests).fixedMark b).onSort s).hom ≫
      (A.actualHomAtlas_modelIso (affineAtlasCover U) (P.fixedVertex b)).hom.onSort ((P.fixedNames b).val.onSort s) =
        ((A.fixedMark b).onSort s).hom := by
  have h := congrArg (fun c => (c.onSort s).hom) (A.regluedDiagram_fixed law U tests b)
  simp only [SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    Functor.mapIso_refl, Functor.mapIso_symm, Iso.refl_trans,
    Iso.symm_symm_eq, Iso.trans_hom, Functor.mapIso_hom] at h
  exact h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
