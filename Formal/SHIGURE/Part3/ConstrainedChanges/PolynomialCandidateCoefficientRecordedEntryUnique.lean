import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedEntryAction

/-! # Uniqueness of the transported GL on a coefficient test

## Implementation notes

Use the original matrix in its specified frames. On the new
atlas evaluate the arrow actually reconstructed by fullness.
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

local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))

variable (X Y : Σ i, RecordedCandidate decl i)
local notation "Xf" => coefficientRecordedFamily f decl X
local notation "Yf" => coefficientRecordedFamily f decl Y

open PolynomialCandidateNativePins

variable (a : RecordedMatrixHom J decl X Y)
    (z : (P X.1).shape.Vertex) (r : (X.2.1.comparisonCover Y.2.1).I₀)
    (s : ((P X.1).signature z).SortType)

local notation "R" => MarkedAffineCandidate.comparisonCover
    (Sigma.fst (Sigma.snd X)) (Sigma.fst (Sigma.snd Y))
local notation "v" => vertexOfEq (same (Sigma.fst X)) z

variable {Z : Scheme.{u}} (q : Z ⟶ (X.2.1.comparisonCover Y.2.1).X r) (g : Z ⟶ U.left)
    (h : g ≫ f.left = q ≫ (X.2.1.comparisonCover Y.2.1).f r)

/-- The matrix read from the re-extracted arrow of Theorem 8.6
is uniquely determined in the pulled frames, even for nonflat
maps of coefficient rings. -/
theorem coefficientRecordedEntry_iff (B : Matrix.GeneralLinearGroup (Fin ((P X.1).rank z s)) Γ(Z, ⊤)) :
    let L := Marked.freeModuleSheaf Z ((P X.1).rank z s)
    let b := coefficientRecordedArrow J f decl X Y a
    map L ((nativePolynomialPullback g).map (recordedVertexMap J pulled v Xf Yf b))
        (coefficientFrame J f decl v X ((R).f r) q g h (recordedSource J decl X Y z r s)) =
      frameAction
        (coefficientFrame J f decl v Y ((R).f r) q g h (recordedTarget J decl X Y a z r s))
        B ↔ B = Matrix.GeneralLinearGroup.map q.appTop.hom (recordedEntry J decl X Y a z r s) := by
  intro L b
  have e := coefficientRecordedEntry_action J f decl X Y a z r s q g h
  have ht := coefficientFrame_isIso J f decl v Y ((R).f r) q g h (recordedTarget J decl X Y a z r s)
    (recordedTarget_isIso J decl X Y a z r s)
  constructor
  · intro act
    exact frameAction_injective _ ht (act.symm.trans e)
  · intro eqn
    subst B
    exact e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
