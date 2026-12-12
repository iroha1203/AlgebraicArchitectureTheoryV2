import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexReadout

/-! # Naturality on the recovered original vertices

## Implementation notes

Project the whole marked square to an execution object. Cancel the
bounded comparison only after projection to this same vertex.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)

/-- In Theorem 8.6 cancel the bounded-model identification
at the target of a conjugated arrow. -/
private theorem cancelBounded {C : Type*} [Category C] {A B D B' R Q : C}
    (m : A ⟶ B) (n : D ⟶ B') (s : A ≅ R) (t : B ≅ Q)
    (i : D ≅ R) (j : B' ≅ Q)
    (h : m ≫ t.hom = s.hom ≫ i.inv ≫ n ≫ j.hom) :
    m ≫ (t ≪≫ j.symm).hom = (s ≪≫ i.symm).hom ≫ n := by
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The square of independent comparisons in Theorem 8.6 gives
a square on the literal pullback models at each vertex. -/
theorem markedLocusVertex_square :
    letI := G
    letI := H
    ∀ {A B : (markedAtlasLocus J decl).FullSubcategory}
      {R Q : (markedAtlasLocus J pulled).FullSubcategory}
      (a : A ⟶ B) (b : R ⟶ Q)
      (s : R ⟶ (coefficientLocus J f decl).obj A) (t : Q ⟶ (coefficientLocus J f decl).obj B),
      b ≫ t = s ≫ (coefficientLocus J f decl).map a →
      let w := (Quotient.functor S.NamedRelation).obj v
      let i := (independentPulledExecutionIso (same A.obj.1) f A.obj.2.val A.obj.2.property).app w
      let j := (independentPulledExecutionIso (same B.obj.1) f B.obj.2.val B.obj.2.property).app w
      b.hom.val.whole.hom.app w ≫ (t.hom.val.whole.app w ≪≫ j.symm).hom =
        (s.hom.val.whole.app w ≪≫ i.symm).hom ≫ (nativePolynomialPullback f.left).map
          (a.hom.val.whole.hom.app w) := by
  letI := G
  letI := H
  intro A B R Q a b s t square w i j
  have sq := congrArg (fun h : R ⟶ (coefficientLocus J f decl).obj B =>
    h.hom.val.whole.hom.app w) square
  exact cancelBounded _ _ (s.hom.val.whole.app w) (t.hom.val.whole.app w) i j sq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
