import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMilnor

/-! # Finite primitives for the left map in (13.2)

## Implementation notes

Choose the zero terminal value in each finite solution. Exactness
alone gives an unspecified preimage in (13.2), which would not
distinguish the two signs. Tracking these solutions in both columns
computes the actual left map on every sequence.
-/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol Milnor CountableTower CountableTower.Tower
namespace Prefix
variable (b : ℕ → ℤ)

/-- The original projections of the full integer complex. -/
abbrev cutMap (n : ℕ) : globalComplex ⟶ level n :=
  regrade.map (projection (prefixStage ℤ) n)

/-- The rows visible at this stage. -/
def initialRows (n : ℕ) : (prefixStage ℤ).eqs n → ℤ := fun i => b i.val

/-- The cochain in D before passing to the class of the given sequence. -/
abbrev rightHand := Pair.row (global (rows ℤ)) b

/-- Projection of a right hand side restricts the actual equation coordinates. -/
theorem cut_rows (n : ℕ) :
    Pair.target (matrix n) ((cutMap n).f 1 (rightHand b).val) = initialRows b n := by
  refine (congrArg (fun v : ULift.{0} ((prefixStage ℤ).eqs n → ℤ) => v.down)
    (coordinates_apply (projection (prefixStage ℤ) n) (a := 1) (b := 1) rfl
      (rightHand b).val)).trans ?_
  change initialRows (Pair.target (global (rows ℤ)) ((Pair.target (global (rows ℤ))).symm b)) n = _
  rw [AddEquiv.apply_symm_apply]

/-- Choose the solution with terminal value zero at each finite stage. -/
def primitives : Terms level restriction 0 :=
  fun n => (Pair.source (matrix n)).symm (solve n (initialRows b n) 0)

/-- The product differential of these primitives gives the first column. -/
theorem primitives_d :
    productD level restriction 0 1 (primitives b) =
      fun n => (cutMap n).f 1 (rightHand b).val := by
  funext n
  apply (Pair.target (matrix n)).injective
  rw [productD_apply,cut_rows]
  change Pair.target (matrix n) ((Pair.complex (matrix n)).d 0 1
    ((Pair.source (matrix n)).symm _)) = _
  rw [Pair.differential,AddEquiv.apply_symm_apply,solve_eq]

end Prefix

end SHIGURE.Protocol
