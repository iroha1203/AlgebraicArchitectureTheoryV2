import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal

/-! # Restriction of integral solutions and the strict matching map -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Restriction from the integers to any region. -/
def globalCut (A : Region U) (x : Lifts ℤ) : lifts.fiber A :=
  restrict (Int.castRingHom (Coord A)) x

/-- The two ways of restricting an integral solution agree. -/
theorem global_nat {A B : Region U} (h : A ≤ B) (x : Lifts ℤ) :
    lifts.restrict h (globalCut B x) = globalCut A x := by
  apply Subtype.ext
  funext n
  exact map_intCast (cut (code_dvd h)) (x.val n)

/-- Test whether an arbitrary integral sequence gives the required local entries. -/
def castAt (s : Simplex (Fin 2) 0) (x : ℕ → ℤ) (n : ℕ) :
    Coord (overlap U s) := x n

/-- Integral sequences are distinguished by their images over any cover member. -/
theorem cast_injective (s : Simplex (Fin 2) 0) : Function.Injective (castAt s) := by
  intro x y h
  funext n
  exact Int.cast_injective (α := Coord (overlap U s)) (congrFun h n)

/-- The full recurrence may be tested after restriction to one member. -/
theorem reflect (s : Simplex (Fin 2) 0) (x : ℕ → ℤ) (p : lifts.Choices)
    (h : castAt s x = (p s).val) : diff ℤ x = input ℤ := by
  apply cast_injective s
  let f := Int.castRingHom (Coord (overlap U s))
  funext n
  change f (diff ℤ x n) = f (input ℤ n)
  rw [← map_diff,map_input]
  change diff _ (castAt s x) n = _
  rw [h,(solution _).mp (p s).property]

end SHIGURE.Alternating
