import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverQuasiTest
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeClass

/-! # Specified Čech total classes for Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)


namespace Test
open ParallelEdges

/-- The total class vanishes exactly when the two prescribed translations agree. -/
theorem vanishes (v : Bool → F) :
    marked two fixed (ParallelEdges.diagram v) (law v) (coherent v) = 0 ↔
      v false = v true := by
  rw [marked_zero _ _ _ covered,obstruction_zero,solvable]

/-- Equal prescribed translations have a total solution. -/
theorem compatible :
    marked two fixed (ParallelEdges.diagram (inputs 1 1)) (law _) (coherent _) = 0 :=
  (vanishes _).mpr rfl

/-- Local solutions on both pieces cannot remove the nonzero total class. -/
theorem incompatible :
    marked two fixed (ParallelEdges.diagram (inputs 0 1)) (law _) (coherent _) ≠ 0 :=
  fun h => (zero_ne_one : (0 : F) ≠ 1) ((vanishes _).mp h)

end Test

end SHIGURE.Ariadne.CellCover
