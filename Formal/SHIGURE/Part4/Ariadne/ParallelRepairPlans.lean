import Formal.SHIGURE.Part4.Ariadne.ParallelRepairLocal

/-! # Unique local repairs in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
variable (i : Bool)

/-- Actual repairs on the single face indexed by i. -/
abbrev Local := LocalRepair (diagram v) fixed (region i)

/-- The correction on the common edge must equal the specified side. -/
theorem prescribed (a : Local v i) : readLocal v i a.solve.h = v i :=
  (local_iff v i a.solve.h).mp a.solve.equation

/-- Matching the prescribed translation gives a local repair on each side. -/
def plan : Local v i :=
  LocalSolution.realize (H := diagram v) (P := fixed) (U := region i)
    ⟨LocalKernel.cut1 fixed (region i) D (place v (v i)),
      (local_iff v i _).mpr (common_place v (v i))⟩

/-- No other actual local repair has a different lift or operation. -/
def localUnique : Unique (Local v i) where
  default := plan v i
  uniq a := (localRepairEquiv (diagram v) fixed (region i)).injective
    (LocalSolution.ext (read_injective v i ((prescribed v i a).trans (prescribed v i _).symm)))

/-- The two entries in every row of the local repair column. -/
theorem local_pair (x y : F) :
    (readLocal (inputs x y) false (plan (inputs x y) false).solve.h,
      readLocal (inputs x y) true (plan (inputs x y) true).solve.h) = (x,y) :=
  Prod.ext (prescribed _ _ _) (prescribed _ _ _)

end SHIGURE.Ariadne.ParallelEdges
