import Formal.SHIGURE.Part4.Ariadne.LoopInputRepair
import Formal.SHIGURE.Part4.Ariadne.AffineSplitCompose
import Formal.SHIGURE.Part4.Ariadne.AffineSplitMoves

/-! # The two actual factors of the reflection in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision CategoryTheory

/-- Both occurrences of this edge will be split. -/
abbrev repeated := loop .a

/-- The reference operation from p to the new vertex. -/
def firstOp : F ≃ᵃ[F] F := shift F 1

/-- The reference operation returning to p. -/
def secondOp : F ≃ᵃ[F] F := shift F 1 * (LinearEquiv.neg F).toAffineEquiv

/-- The translations by one cancel under composition. -/
theorem factors : secondOp * firstOp = ops repeated := by
  apply AffineEquiv.ext
  intro t
  change 1 + -(1+t) = -t
  abel

/-- Apply Theorem 11.12 to the original reflection with no change of base. -/
def division := factor ops ops repeated firstOp secondOp factors

/-- The split repairs with just the original vertex fixed. -/
abbrev Expanded (S : Set design.Candidate) :=
  Repair (division.frame diagram) (layout repeated design) (scope repeated design eligible S)

/-- The free coordinate is the first translation, added to the reference shift one. -/
def contract (S : Set design.Candidate) : Expanded S ≃ Repairs S × F :=
  splitObjects ops ops repeated firstOp secondOp factors cells (fun _ => -1)
    aligned design eligible S

/-- Every old comparison lifts uniquely between prescribed expansions. -/
def contractHom (S : Set design.Candidate) (a b : Expanded S) :
    (a ⟶ b) ≃ ((contract S a).1 ⟶ (contract S b).1) :=
  oldHom ops ops repeated firstOp secondOp factors cells (fun _ => -1)
    aligned design eligible S a b

end SHIGURE.Ariadne.DoubleLoop
