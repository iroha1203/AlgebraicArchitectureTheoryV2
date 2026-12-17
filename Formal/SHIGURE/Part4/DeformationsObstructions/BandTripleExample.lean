import Formal.SHIGURE.Part4.DeformationsObstructions.BandCoherent
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExample

/-! # An actual defect on the repeated cover -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- Agreed identifications. -/
def standard : Band diagram coeff := signed (fun _ => AddEquiv.refl ℤ)

/-- The same translation on every strictly ordered pair. -/
def constant (n : ℤ) : Transitions diagram := fun _ => n

/-- These arrows respect all identifications. -/
theorem compatible (n : ℤ) : Aligned standard (constant n) :=
  fun s => aligned (overlap repeated s) (s 0) (s 1) n

/-- The composition contributes two copies of the translation and the inverse
of the direct map removes just one of them. -/
theorem constant_defect (n : ℤ) (s : Simplex (Fin 4) 2) :
    (constant n).discrepancy standard s = n := by
  apply (standard.ratio_eq _ _ _).mpr
  rfl

/-- The identity transitions satisfy the triple relation. -/
theorem zero_defect : (constant 0).discrepancy standard = 0 :=
  funext (constant_defect 0)

/-- Unit translations fail that relation on the given triple. -/
theorem nonzero_defect (s : Simplex (Fin 4) 2) :
    (constant 1).discrepancy standard s ≠ 0 := by
  rw [constant_defect]
  exact (one_ne_zero : (1 : ℤ) ≠ 0)

/-- The first three of the four names provide a real triple. -/
def firstThree : Simplex (Fin 4) 2 :=
  OrderEmbedding.ofStrictMono (fun i : Fin 3 => i.castSucc)
    (by intro i j h; exact h)

/-- Compatible identifications make the identity family coherent. -/
theorem coherent_zero : (constant 0).Coherent :=
  ((constant 0).discrepancy_zero standard).mp zero_defect

/-- Unit arrows fail the actual composition equation on the first three members. -/
theorem incoherent_one : ¬ (constant 1).Coherent :=
  fun h => nonzero_defect firstThree
    (congrFun (((constant 1).discrepancy_zero standard).mpr h) firstThree)

/-- The identity family itself fails alignment if one identification is reversed. -/
theorem misaligned :
    ¬ Aligned (signed (fun i => if i = 0 then AddEquiv.neg ℤ else AddEquiv.refl ℤ))
      (constant 0) := by
  intro h
  let s := pair (show (0 : Fin 4) < 1 by decide)
  exact reversed (overlap repeated s) (h s)

end Test

end SHIGURE.Banded
