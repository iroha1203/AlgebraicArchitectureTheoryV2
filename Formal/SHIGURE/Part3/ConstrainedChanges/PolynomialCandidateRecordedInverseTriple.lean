import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedLeg

/-! # The original inverse variables on every triple overlap

## Implementation notes

An arbitrary affine test of the triple intersection is specified
by its three legs over the base. Use the three induced frames,
not a common basis or an equality of the three polynomial values.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)

variable {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left)

local notation "leg" => recordedLeg decl i X q
local notation "adm" => MarkedAffineCandidate.evaluate_admits C (decl i) (Sigma.snd X)

/-- Theorem 8.6. Transport the stored record on the first chart by
two frame comparisons or by the direct one. Both routes give the
actual last inverse entry of Definition 8.5 on every affine test of
the triple overlap, with no equality of the three unit values required. -/
theorem recordedInverse_triple (stable : (A).OriginalAllowedExtrasInvariant (decl i))
    (r s t : (C).U.I₀) (f : Spec (.of R) ⟶ Spec ((C).U.X r))
    (g : Spec (.of R) ⟶ Spec ((C).U.X s)) (l : Spec (.of R) ⟶ Spec ((C).U.X t))
    (hf : f ≫ (C).U.f r = q) (hg : g ≫ (C).U.f s = q) (hl : l ≫ (C).U.f t = q)
    (j : (P i).UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    let a := (leg r f hf).property.1
    let b := (leg s g hg).property.1
    let c := (leg t l hl).property.1
    let w := (A).atlasInverseRecord (decl i) stable adm a
    w.inverse j = chartEntryMap f (recordedInverse decl i X r j) ∧
      ((A).transferAllowedExtraWitness (decl i) stable a b w).inverse j =
        chartEntryMap g (recordedInverse decl i X s j) ∧
      ((A).transferAllowedExtraWitness (decl i) stable b c
        ((A).transferAllowedExtraWitness (decl i) stable a b w)).inverse j =
        chartEntryMap l (recordedInverse decl i X t j) ∧
      ((A).transferAllowedExtraWitness (decl i) stable a c w).inverse j =
        chartEntryMap l (recordedInverse decl i X t j) := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  intro a b c w
  let endRecord := (A).atlasInverseRecord (decl i) stable adm c
  have h := (A).transferredInverse_unique (decl i) stable a b c w endRecord j
  have last := recordedLeg_inverse decl i X q t l hl j endRecord
  exact ⟨recordedLeg_inverse decl i X q r f hf j w, recordedLeg_inverse decl i X q s g hg j _,
    h.1.trans last, h.2.trans last⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
