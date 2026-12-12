import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRouteNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComponentIndex

/-! # The coefficient action on the whole marked execution

## Implementation notes

Project to the two data which determine a comparison. Work
with the original quotient execution on both sides.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (g : V ⟶ U)

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J

/-- The original quotient execution of Definition 8.5 at the given
lawful marked object, without forgetting the index in the source. -/
def originalExecution (D : Σ i, IndependentLawfulObjects (P := P) T i) :=
  independentDiagramAtShape (same D.1) D.2.val D.2.property

/-- The specified bounded-model identification in Theorem 8.6
at the object of the actual pullback functor. -/
def originalExecutionChange (D : Σ i, IndependentLawfulObjects (P := P) T i) :
    letI := GT
    letI := GU
    originalExecution (same := same) D ⋙ nativePolynomialPullback f.left ≅
      originalExecution (same := same) ((pull f).obj D) :=
  independentPulledExecutionIso (same D.1) f D.2.val D.2.property

variable {D E : Σ i, IndependentLawfulObjects (P := P) T i}

/-- The original coefficient action of Theorem 8.6 preserves
the given translation of Definition 8.5 itself. -/
theorem originalChange_index :
    letI := GT
    letI := GU
    ∀ m : D ⟶ E, ((pull f).map m).val.index = m.val.index := by
  letI := GT
  letI := GU
  intro m
  rfl

/-- The original coefficient change in Theorem 8.6 acts on every
path by the comparison conjugated by the bounded identifications. -/
theorem originalChange_whole :
    letI := GT
    letI := GU
    ∀ m : D ⟶ E, ((pull f).map m).val.whole =
      transportWhole (nativePolynomialPullback f.left)
        (originalExecutionChange J f D) (originalExecutionChange J f E) m.val.whole := by
  letI := GT
  letI := GU
  intro m
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
