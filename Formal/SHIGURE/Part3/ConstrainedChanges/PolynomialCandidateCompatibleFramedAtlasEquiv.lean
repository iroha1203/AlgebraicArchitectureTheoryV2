import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAffineAtlasEquiv
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasOverlap

/-! # Restrict the framed equivalence to mixed descent in Theorem 8.6

## Implementation notes

The two independent overlap tests compare the actual transition
arrows. Local relations hold before the restriction. The quotient
execution agrees with the ordinary diagram obtained by descent.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover}

/-- The mixed matrix tests on the atlas characterize the native descent
laws of the realized operations and all of their actual generators. -/
theorem ExplicitAffineAtlas.matrix_iff_native_laws (D : ExplicitAffineAtlas P U) :
    (∀ e s, D.matrixOverlap e s) ↔ D.toFramedNative.native.Laws :=
  ⟨fun h => D.nativeLaws fun e => (D.matrixOverlap_iff_mixedCompatible e).mp (h e),
   fun h e => (D.matrixOverlap_iff_mixedCompatible e).mpr (h.edge e)⟩

/-- Restrict the same equivalence to the independently specified descent
conditions on the two sides. -/
def compatibleFramedAtlasEquiv (P : PolynomialDiagramSpec k) (U : X.AffineOpenCover) :
    {D : ExplicitAffineAtlas P U // ∀ e s, D.matrixOverlap e s} ≃
      {D : {B : FramedNativeAtlas P (affineAtlasCover U) // ∀ r, B.Shared r} // D.val.native.Laws} :=
  (framedAffineAtlasEquiv P U).subtypeEquiv fun D => D.matrix_iff_native_laws

/-- Evaluating a compatible chart atlas gives exactly the whole native
execution of its image under the restricted equivalence. -/
theorem compatibleFramedAtlas_execution
    (D : {D : ExplicitAffineAtlas P U // ∀ e s, D.matrixOverlap e s}) :
    let B := compatibleFramedAtlasEquiv P U D
    D.val.executionOfMatrices D.property = B.val.val.native.descendedDiagram B.property := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
