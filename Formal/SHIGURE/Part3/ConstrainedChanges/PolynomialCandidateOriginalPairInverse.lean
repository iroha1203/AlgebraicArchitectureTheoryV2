import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPairIso

/-! # The inverse compositor in the original marked groupoid

## Implementation notes

Identify the inverse of the natural isomorphism with the actual
groupoid inverse before computing either projection.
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
variable (D : Σ i, IndependentLawfulObjects (P := P) T i)

/-- The comparison from direct to iterated pullback in Theorem
8.6 inverts the chosen arrow of the original marked groupoid. -/
theorem originalPairIso_inverse :
    letI := GT
    letI := GU
    letI := GV
    (originalPairIso J f g).inv.app D = Groupoid.inv (originalPairComponent J f g D).hom := by
  letI := GT
  letI := GU
  letI := GV
  change (originalPairComponent J f g D).inv = _
  apply (cancel_epi (originalPairComponent J f g D).hom).mp
  rw [Iso.hom_inv_id, Groupoid.comp_inv]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
