import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Regular sequences in quotient rings (Appendix C.2)

The action of each scalar on the quotient module of the ring is multiplication
by its residue class. This gives the criterion used in the dimension formula.
-/

namespace SHIGURE.RationalPoint

universe u
variable {R : Type u} [CommRing R]

/-- The definition in Appendix C.2 agrees with mathlib's regularity on the
ring as a module over itself. This comparison applies to every commutative
ring, before specializing to the local ring at a rational point. -/
theorem regular_iff (rs : List R) :
    RingTheory.Sequence.IsRegular R rs ↔
      (∀ i (hi : i < rs.length), Ideal.Quotient.mk (Ideal.ofList (rs.take i)) rs[i] ∈
        nonZeroDivisors (R ⧸ Ideal.ofList (rs.take i))) ∧
      Nontrivial (R ⧸ Ideal.ofList rs) := by
  have htop (I : Ideal R) : I • (⊤ : Submodule R R) = I := I.mul_top
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff,
    Ideal.Quotient.nontrivial_iff]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [htop, ← isRegular_iff_mem_nonZeroDivisors, ← isLeftRegular_iff_isRegular,
      isLeftRegular_iff, ← Ideal.Quotient.algebraMap_eq, isSMulRegular_algebraMap_iff]
  · rw [htop, ne_comm]

end SHIGURE.RationalPoint
