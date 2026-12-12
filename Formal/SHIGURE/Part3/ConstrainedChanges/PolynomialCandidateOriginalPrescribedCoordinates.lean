import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraCoefficientIso

/-! # Specified coordinate values in one original affine test in Definition 8.5 -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)
    (fixed : OriginalExtraCoordinates P T)

/-- The Gamma-Spec readout of an allowed original test has the same declared
coordinate values as sections in its actual affine frame. -/
theorem allowed_hasOriginalFixedCoordinates (allowed : OriginalAffineTest.Allowed A t fixed) :
    ∀ i : fixed.labels, (A.framedExtraTest t).readout.coordinates i.val = q.appTop.hom (fixed.value i) := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let f := extraTestΓSpecAlgHom (T := T) q
  intro i
  apply e.injective
  have coordinate := congrFun ((A.framedExtraTest t).readout.mapCoefficients_coordinates f) i.val
  have read := congrArg (fun x : P.RawData R => x.coordinates i.val) (A.framedExtraTest_readout t)
  exact (coordinate.symm.trans read).trans (allowed i.val i.property)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
