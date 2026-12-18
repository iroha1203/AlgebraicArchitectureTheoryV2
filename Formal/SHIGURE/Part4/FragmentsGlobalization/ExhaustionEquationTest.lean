import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationLimit

/-! # Actual projections of the protocol tower of equation (13.4) -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations.Protocol
variable (R : Type u) [CommRing R]

/-- The two adjacent zeroes solve the homogeneous equation. The constant
one cochain does not, already over the first two integers. -/
theorem contrast :
    global (rows ℤ) 0 0 = 0 ∧ global (rows ℤ) (fun _ => 1) 0 ≠ 0 := by
  rw [equation,equation]
  exact ⟨rfl,by decide⟩

/-- Restricting the global equations through the limit agrees with direct
projection in the protocol tower, also when the first stage has no equation. -/
theorem prefix_evaluate (n : ℕ) :
    (iso (prefixStage R)).hom ≫
      evaluate (D := fun k => regrade.obj (part (prefixStage R) k))
        (fun k => regrade.map (transition (prefixStage R) k)) n =
      regrade.map (projection (prefixStage R) n) :=
  iso_evaluate _ n

/-- Every transition of this protocol tower is onto in every degree. -/
theorem prefix_onto (n : ℕ) (b : ℤ) :
    Function.Surjective ((regrade.map (transition (prefixStage R) n)).f b) :=
  integer_onto _ n b

end Equations.Protocol

end SHIGURE.Exhaustion
