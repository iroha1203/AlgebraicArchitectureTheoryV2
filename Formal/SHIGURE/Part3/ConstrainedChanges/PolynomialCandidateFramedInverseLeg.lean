import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedInverseEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseTriple

/-! # Reading the descended family on any leg of the normal form

## Implementation notes

The test ring can see several charts in different bases. Read
the entry through its own leg, so no comparison of distinct unit
values is required. The leg includes tests of triple overlaps.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)


local notation "H" => independentMarkedGroupoid J (readWithInverses decl)

variable (stable : ∀ i (A : IndependentMarkedDiagram (P i) T), A.OriginalRelations →
    A.admitsMarkedAtlas (decl i) → A.OriginalAllowedExtrasInvariant (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => framedNormalForm J decl

/-- Theorem 8.6. The complete family delivered by the equivalence
recovers the actual inverse entry in the local expression normal
form, on every affine leg of each chart. -/
theorem framedInverseEquivalence_leg (x : FramedSyntax J decl)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left) :
    letI := H
    letI := M
    let X := (N).obj x
    let Y := (framedInverseEquivalence J decl stable).functor.obj x
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    ∀ (r : X.2.1.U.I₀) (g : Spec (.of R) ⟶ Spec (X.2.1.U.X r))
      (h : g ≫ X.2.1.U.f r = q) (j : (P X.1).UnitName),
      let t := recordedLeg decl X.1 X.2 q r g h
      (Y.2.2.val R q t.val t.property.1).inverse j =
        chartEntryMap g (recordedInverse decl X.1 X.2 r j) := by
  letI := H
  letI := M
  intro X Y
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  intro r g h j t
  exact recordedLeg_inverse decl X.1 X.2 q r g h j (Y.2.2.val R q t.val t.property.1)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
