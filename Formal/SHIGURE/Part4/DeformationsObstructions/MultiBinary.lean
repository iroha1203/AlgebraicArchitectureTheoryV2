import Formal.SHIGURE.Part4.DeformationsObstructions.MultiZero
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointClass
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairLine

/-! # The lower-order point for two tangent directions in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v : Tangent S)

/-- Tangent directions kill the linear coefficient on every relation. -/
theorem tangent_zero (x : S.toExtension.ker) :
    (terms (center S) x.val).d u.val = 0 :=
  (tangent_iff S u.val).mp u.property x

/-- Evaluation of a relation leaves precisely its mixed coefficient
on the uncorrected pair. -/
theorem binary_value (x : S.toExtension.ker) :
    aeval (pairAt (center S) u.val v.val 0) x.val =
      (pairTop k).line ((terms (center S) x.val).b u.val v.val) := by
  rw [read_pair,center_zero,tangent_zero,tangent_zero]
  rfl

/-- The lower point is defined before any pair correction is chosen. -/
theorem binary_exists :
    ∃ y : Based (pairTop k) A, ∀ i, y.point (S.val i) =
      (pairTop k).project (pairAt (center S) u.val v.val 0 i) :=
  Based.exists_point S _ _ (fun _ => rfl) (fun x => ⟨_,(binary_value S u v x).symm⟩)

/-- The canonical pair point modulo the square of the augmentation ideal. -/
def binaryPoint : Based (pairTop k) A := (binary_exists S u v).choose

/-- Evaluation on generators fixes this point uniquely. -/
theorem binary_point (i : ι) :
    (binaryPoint S u v).point (S.val i) =
      (pairTop k).project (pairAt (center S) u.val v.val 0 i) :=
  (binary_exists S u v).choose_spec i

end SHIGURE.Mixed
