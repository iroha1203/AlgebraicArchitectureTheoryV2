import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleExists
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairFailure

/-! # Testing the simultaneous correction condition of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

variable [Nontrivial k]

/-- The obstructed pair cannot be retained even with zero third direction. -/
theorem no_choices :
    ¬ Nonempty (Corrections (coords k) ⟨_,(directions k).1⟩ ⟨_,(directions k).2⟩ 0) :=
  fun h => nonzero k ((corrections_iff _ _ _ _).mp h).1

omit [Nontrivial k] in
/-- Keeping only the first direction removes all pair obstructions. -/
theorem has_choices :
    Nonempty (Corrections (coords k) ⟨_,(directions k).1⟩ 0 0) :=
  (corrections_iff _ _ _ _).mpr ⟨map_zero _,map_zero _,map_zero _⟩

end Test.PairPoint

end SHIGURE.Mixed
