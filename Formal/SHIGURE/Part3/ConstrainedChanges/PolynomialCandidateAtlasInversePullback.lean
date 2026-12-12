import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverseRecord
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEntryAlgebra
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseOfEntries

/-! # The inverse on arbitrary affine legs

## Implementation notes

Normalize the local ring map by the original Gamma-Spec
identifications. Compare only after transport to the final frame.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (decl : OriginalExtraCoordinates P T)
    (inv : A.OriginalAllowedExtrasInvariant decl) (admitted : A.admitsMarkedAtlas decl)
    {q : Spec (.of R) ⟶ T.left} {a b c : A.OriginalAffineTest q}
    (ha : OriginalAffineTest.Allowed A a decl) (hb : OriginalAffineTest.Allowed A b decl)
    (hc : OriginalAffineTest.Allowed A c decl)
local notation "record" => atlasInverseRecord A decl inv admitted

variable (g : Spec (.of S) ⟶ Spec (.of R))

/-- Theorem 8.6. The actual descent inverse of Definition 8.5
is sent along the entry map on a restricted test, without flatness. -/
theorem atlasInverseRecord_pullback (j : P.UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ q)).toAlgebra
    (record (A.pulledOriginalTest_allowed decl a g ha)).inverse j =
      chartEntryMap g ((record ha).inverse j) := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ q)).toAlgebra
  let φ := chartEntryAlgHom (𝟙 T) q (g ≫ q) g (Category.comp_id _).symm
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.inverse_of_entries
    φ (A.pulledOriginalTest_entry a g) (record ha)
      (record (A.pulledOriginalTest_allowed decl a g ha)) j

/-- Theorem 8.6. Changing frames twice and restricting agree
with restricting first and changing directly. Both procedures use
the inverse of the destination value of Definition 8.5. -/
theorem atlasInverseRecord_mixed (j : P.UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ q)).toAlgebra
    chartEntryMap g ((A.transferAllowedExtraWitness decl inv hb hc
      (A.transferAllowedExtraWitness decl inv ha hb (record ha))).inverse j) =
      (A.transferAllowedExtraWitness decl inv (A.pulledOriginalTest_allowed decl a g ha)
        (A.pulledOriginalTest_allowed decl c g hc)
        (record (A.pulledOriginalTest_allowed decl a g ha))).inverse j := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ q)).toAlgebra
  rw [(A.atlasInverseRecord_triple decl inv admitted ha hb hc).1, atlasInverseRecord_change]
  exact (A.atlasInverseRecord_pullback decl inv admitted hc g j).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
