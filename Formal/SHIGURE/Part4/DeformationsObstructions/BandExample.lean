import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData

/-! # Conjugation with aligned and mismatched identifications -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- For aligned signs every integer arrow intertwines the identifications. -/
theorem aligned (A : Region repeated) (i j : Fin 4) (f : ℤ) :
    (signed (fun _ => AddEquiv.refl ℤ)).Central (hi := inside A i) (hj := inside A j) f :=
  fun _ a => add_comm (a : ℤ) f

/-- At the same objects and even for the identity arrow, reversing
one identification spoils the conjugation condition. -/
theorem reversed (A : Region repeated) :
    ¬(signed (fun i => if i = 0 then AddEquiv.neg ℤ else AddEquiv.refl ℤ)).Central
      (hi := inside A 0) (hj := inside A 1) (0 : ℤ) := by
  intro h
  have e : (1 : ℤ) + 0 = 0 + -1 := h le_rfl (1 : ℤ)
  exact (by decide : (1 : ℤ) + 0 ≠ 0 + -1) e

end Test

end SHIGURE.Banded
