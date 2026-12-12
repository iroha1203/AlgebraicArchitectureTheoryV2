import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePulledOriginalConditions

/-! # Chart entries along an arbitrary affine map

## Implementation notes

Normalize both ends of the sections map via Gamma-Spec. The
underlying scalar action depends only on the leg of affine schemes.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) {q : Spec (.of R) ⟶ T.left}
    (t : A.OriginalAffineTest q) (g : Spec (.of S) ⟶ Spec (.of R))

/-- The ring map on entries for the affine leg in Theorem 8.6. -/
def chartEntryMap : R →+* S :=
  (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.toRingHom.comp
    (g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom)

/-- For the entry calculation in Theorem 8.6 use the Gamma-Spec
normalization of the chosen affine test of Definition 8.5. -/
private theorem normalizedEntry (i : P.Coordinate) :
    (OriginalAffineTest.readout A t).coordinates i =
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv ((A.framedExtraTest t).readout.coordinates i) := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  rw [← A.framedExtraTest_readout t, PolynomialDiagramSpec.RawData.mapCoefficients_coordinates]
  rfl

/-- Every operation coefficient, rectangular generator entry and
retained parameter of Theorem 8.6 follows the same chart map. -/
theorem pulledOriginalTest_entry (i : P.Coordinate) :
    (OriginalAffineTest.readout A (A.pulledOriginalTest t g)).coordinates i =
      chartEntryMap g ((OriginalAffineTest.readout A t).coordinates i) := by
  let X := extraTestOver (T := T) q
  let Y : Over (Spec (.of k)) := Over.mk (g ≫ X.hom)
  let f : Y ⟶ X := Over.homMk g rfl
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra X
  letI : Algebra k Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsAlgebra Y
  let φ : Γ(Spec (.of R), ⊤) →ₐ[k] Γ(Spec (.of S), ⊤) := SHIGURE.globalSectionsMap f
  rw [A.normalizedEntry, A.normalizedEntry, ← A.pulledOriginalTest_readout,
    (A.framedExtraTest t).readout_pullback g φ rfl, PolynomialDiagramSpec.RawData.mapCoefficients_coordinates]
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let u := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  let x := (A.framedExtraTest t).readout.coordinates i
  change u (g.appTop.hom x) = u (g.appTop.hom (e.symm (e x)))
  rw [e.symm_apply_apply]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
