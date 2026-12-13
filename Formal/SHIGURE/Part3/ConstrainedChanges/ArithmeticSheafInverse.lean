import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseTriple

/-! # The actual inverse records with arithmetic Laws on triple overlaps

Theorem 8.6 requires comparison invariance for the original extra
conditions. The compiled locus satisfies this from the original data,
including when allowed frames have different unit values.

## Implementation notes

The private abbreviation expands to the four equalities of the existing
triple calculation. Specializing the four transfers separately would
repeat the comparison of the evaluated diagram for each inverse.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

section

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)

variable {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left)

local notation "leg" => recordedLeg decl i X q
local notation "adm" => MarkedAffineCandidate.evaluate_admits C (decl i) (Sigma.snd X)

/-- The four entry equalities of Theorem 8.6 on an arbitrary affine test.
Keeping the coefficient presentation abstract here prevents unfolding
the recovered diagram while comparing the four transfer expressions. -/
private abbrev Triple (stable : (A).OriginalAllowedExtrasInvariant (decl i))
    : Prop :=
  ∀ (r s t : (C).U.I₀) (f : Spec (.of R) ⟶ Spec ((C).U.X r))
    (g : Spec (.of R) ⟶ Spec ((C).U.X s)) (l : Spec (.of R) ⟶ Spec ((C).U.X t))
    (hf : f ≫ (C).U.f r = q) (hg : g ≫ (C).U.f s = q) (hl : l ≫ (C).U.f t = q)
    (j : (P i).UnitName),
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
        chartEntryMap l (recordedInverse decl i X t j)

/-- Use the original triple calculation for all prescribed chart legs. -/
private theorem triple_all :
    (A).OriginalAllowedExtrasInvariant (decl i) → ∃ stable, Triple decl i X q stable :=
  fun stable => ⟨stable, recordedInverse_triple decl i X q stable⟩

end

variable {k : Type u} [CommRing k] {I : Type u}
  {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i))
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

/-- The arithmetic extension of the original comparison condition
applies directly to diagrams over the compiled specification. -/
theorem unmark_invariant {Q : PolynomialDiagramSpec k} (M : DiagramLaws Q)
    (B : IndependentMarkedDiagram M.compile T) (e : OriginalExtraCoordinates Q T)
    (h : (M.unmark B).OriginalAllowedExtrasInvariant e) :
    B.OriginalAllowedExtrasInvariant (M.labels e) :=
  M.frames_invariant (M.unmark B) e h

/-- Both composites along the original legs recover the last inverse
with only the original extra invariance as input. -/
theorem arithmeticInverse_triple (i : I)
    (X : RecordedCandidate (P := fun j => (L j).compile) (T := T) (fun j => (L j).labels (d j)) i)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left)
    (h : ((L i).unmark X.1.evaluate.val).OriginalAllowedExtrasInvariant (d i)) :
    ∃ stable, Triple (fun j => (L j).labels (d j)) i X q stable := by
  apply triple_all
  exact unmark_invariant (L i) X.1.evaluate.val (d i) h

end SHIGURE.ConstrainedChanges.DiagramLaws
