import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawExt
import Mathlib.Algebra.Field.ZMod

/-! # Counting obstruction classes over the binary field in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open scoped Polynomial

namespace Test

/-- The original point has two obstruction classes, and the new
point only the zero class. Both counts use the full cotangent complex. -/
theorem counts :
    let k := ZMod 2
    letI := (old k).toAlgebra
    letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
    Nat.card (Cotangent.extGroup (CommAlgCat.of k (Plane k)) (ModuleCat.of (Plane k) k) 1) = 2 ∧
    Nat.card (Cotangent.extGroup (CommAlgCat.of k k[X]) (ModuleCat.of k[X] k) 1) = 1 := by
  let k := ZMod 2
  letI := (old k).toAlgebra
  letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
  exact ⟨(Nat.card_congr (oldExt k).toEquiv).trans
    (Nat.card_eq_fintype_card.trans (ZMod.card 2)),
    Nat.card_eq_one_iff_unique.mpr ⟨new_ext_subsingleton k,⟨0⟩⟩⟩

end Test

end SHIGURE.AxisLaw
