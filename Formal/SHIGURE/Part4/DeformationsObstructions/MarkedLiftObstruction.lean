import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-!
# The specified obstruction for a marked diagram (Theorem 12.2)

The class lives in the Ext group computed by the full cotangent complex.
Its defining point is recovered from the diagram before any lift is chosen.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open CategoryTheory SemanticChanges.CompletionCandidates
open ConstrainedChanges ConstrainedChanges.FinitePolynomialCandidateBaseChange

universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R)
  (hp : Function.Surjective π)

/-- The actual quotient algebra of the diagram, including all inverse equations. -/
abbrev algebra : CommAlgCat.{u} k := CommAlgCat.of k P.chart.CoordinateRing

/-- Formula (12.1) with the kernel coefficients at the specified diagram. -/
def obstruction :
    Cotangent.extGroup (algebra P) (Cotangent.coefficients (algebra P) (point P D) π hp) 1 :=
  Cotangent.specifiedExt (algebra P) (point P D) π hp

/-- The marked semantic diagram lifts exactly when its specified class vanishes. -/
theorem obstruction_zero_iff (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction P D π hp = 0 ↔ Nonempty (Solutions P D π) := by
  rw [obstruction, Cotangent.specifiedExt_zero_iff _ _ _ _ h]
  exact ⟨fun ⟨g, hg⟩ => ⟨lifts P D π ⟨g, hg⟩⟩, fun ⟨E⟩ =>
    ⟨((lifts P D π).symm E).val, ((lifts P D π).symm E).property⟩⟩

end SHIGURE.MarkedLift
