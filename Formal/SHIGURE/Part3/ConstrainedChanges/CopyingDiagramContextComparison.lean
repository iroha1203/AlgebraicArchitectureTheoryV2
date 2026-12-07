import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDiagramFamilyModes
import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter

/-! # Whole native copying context comparisons on diagrams

This nonaggregate leaf separates native copying context endpoints from the
other diagram modes. All original model maps, contexts and naturality cells
are retained in the same complete diagram comparison.

Implementation notes: the accepted native strong context change is lifted by
source5's existing diagram comparison. Its whole naturality cell is the
original native copying cell, and the coefficient/context comparison consumes
the original retained context-inclusion arrow. No comparison certificate is
input; this is the previously accepted construction in its own performance unit.
-/

universe u j hj s hs
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace NativeCopyingDiagramContext
open SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations
variable {I : Type s} [Category.{hs} I]
  (D : SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.{u} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
  (J : Type j) [Category.{hj} J]

/-- Native copying declaration reducts induce the same full diagram comparison using the original chosen records. -/
def comparison := diagramFamilyComparison J (FamilyComparison.ofStrong (D.copyingContextChange inside R))

/-- The whole copying context/theory diagram cell is induced by the original native copying cell, retaining every model, vertex and comparison. -/
theorem interchange {i l : I} (f : i ⟶ l) :
    (comparison D inside R J).naturality f.op =
      diagramMeaningTransportIso J (D.copyingContextInterchange inside R f) := rfl

/-- The actual scheme/context comparison uses the original native context interpretation, with copying unit and compositor cells. -/
def coefficientInterchange {S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (b : R ⟶ S) (i : I) :=
  nativeDiagramInterchange (SHIGURE.SemanticChanges.CopyingTheory.copyingRows.assemble
    SHIGURE.SemanticChanges.CopyingTheory.copyingUnitNatural
    SHIGURE.SemanticChanges.CopyingTheory.copyingCompNatural) J b
    ((SHIGURE.SemanticChanges.SetTheory.contextTheory (D.presentation i)).map (homOfLE (inside i)))

end NativeCopyingDiagramContext

end SHIGURE.ConstrainedChanges
