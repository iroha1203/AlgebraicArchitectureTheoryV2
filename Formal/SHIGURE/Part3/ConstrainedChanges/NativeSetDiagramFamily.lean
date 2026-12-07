import Mathlib.Algebra.Category.CommAlgCat.Basic
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation

/-! # Actual Set model rows on arbitrary diagrams -/

universe u j hj
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open PrimitiveCoefficientTheoryEvaluation

/-- Actual set models use the original native coefficient family at the selected theory. -/
def nativeSetDiagramMeaning (k : Type u) [CommRing k] (T : Theory.{u}) :=
  coefficientFiber (SHIGURE.SemanticChanges.setCoefficientFamily (CommAlgCat.{u} k)) T

/-- All set-model diagrams and complete comparisons inherit actual coefficient transport. -/
def nativeSetDiagramFamily (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] := diagramGroupoidFamily (nativeSetDiagramMeaning k T) J

/-- The set fiber is the entire native Model category, not an evaluation image. -/
theorem nativeSetDiagramFamily_obj (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] (S : CommAlgCat.{u} k) :
    (nativeSetDiagramFamily k T J).obj (.mk S) = Cat.of (Core (J ⥤ Model T)) := rfl

/-- Set coefficient transport is the whole identity functor on actual diagrams and every comparison. -/
theorem nativeSetDiagramFamily_transport (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((nativeSetDiagramFamily k T J).map f.toLoc).toFunctor = 𝟭 (Core (J ⥤ Model T)) := rfl

end SHIGURE.ConstrainedChanges
