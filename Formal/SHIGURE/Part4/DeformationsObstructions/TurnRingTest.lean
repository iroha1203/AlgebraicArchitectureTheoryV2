import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingQuotient

/-! # A genuine period and a surviving reading -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
namespace Test

/-- One vertex and no edges, covered by one member. -/
def lone (_ : Unit) : Set (Unit ⊕ Empty) := Set.univ

local notation "X" => op (piece lone ())

/-- The prescribed period is zero in the generated ring. -/
theorem period_zero (m : ℕ) :
    (equations m lone).residual X (write (piece lone ()).val (m : ℤ)) () () = 0 :=
  (equations m lone).symbolic_zero X () ()

/-- The reading one does survive when the period is at least two. -/
theorem one_survives (m : ℕ) [NeZero m] (h : 2 ≤ m) :
    (equations m lone).residual X (write (piece lone ()).val (1 : ℤ)) () () ≠ 0 := by
  intro e
  have he := congrArg (residues m lone X) e
  rw [map_zero] at he
  have t : (↑(1 : ℤ) : ZMod m) = 0 :=
    congrArg (fun s : scalars (ZMod m) (piece lone ()).val => s.val ⟨(),trivial⟩) he
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
  have k := Int.le_of_dvd (by decide : (0 : ℤ) < 1) d
  omega

end Test

end Graph
end SHIGURE.Rotation
