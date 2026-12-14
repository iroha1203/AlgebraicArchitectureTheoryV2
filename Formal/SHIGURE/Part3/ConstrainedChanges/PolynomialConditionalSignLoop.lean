import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignMatrixRecovery

/-! # A comparison invisible to either endpoint

## Implementation notes

Keep the original translation in the admitted diagram.
Both endpoint actions are identities on the native models.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for Construction 8.8. A single translation object has a nonidentity loop whose image under
each endpoint projection is the identity. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral
local notation "gate" => markedAtlasLocus index decl

/-- The one generator on the integral nonlinear example of Definition 8.5. -/
abbrev signEdge : twoSignSpec.shape.Edge := ⟨(), (), ()⟩

/-- Use the actual integral diagram and its original positive atlas. -/
abbrev signAdmitted :
    letI := G
    ObjectProperty.FullSubcategory gate :=
  letI := G
  ⟨⟨star, twoSignDiagram, twoSignRelations⟩, twoSign_admits⟩

/-- Corollary 8.9. The comparison has a nonidentity translation
index and fixes every theory, name and component. -/
def signLoop :
    letI := G
    signAdmitted ⟶ signAdmitted := by
  letI := G
  let read := readIndependentLawfulObjects (P := fun _ : Index => twoSignSpec) integral
  let rows := ofIndependentDiagrams (alignment := fun _ : Index => rfl) read
  let m := Comparison.refl (N := rows) (T := index.theory) signAdmitted.obj
  exact ⟨⟨⟨(show star ⟶ star from Equiv.swap false true), m.whole, m.vertex_base⟩,
    PreservesNamedPins.refl (N := rows) (T := index.theory)
      (marks := independentNamedPins index read) signAdmitted.obj⟩⟩

/-- The comparison of Corollary 8.9 remains nonidentity. -/
theorem signLoop_ne :
    letI := G
    signLoop ≠ 𝟙 signAdmitted := by
  letI := G
  intro h
  have e := congrArg (fun m : signAdmitted ⟶ signAdmitted =>
    (show Equiv.Perm Bool from m.hom.val.index) false) h
  change true = false at e
  cases e

/-- Both choices of end in Construction 8.8 see the identity. -/
theorem signLoop_map (side : EndpointChoice) :
    letI := G
    (gatedIndependentIndexedEdge index integral gate signEdge ⋙ side.functor _).map signLoop =
      𝟙 _ := by
  letI := G
  cases side <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
