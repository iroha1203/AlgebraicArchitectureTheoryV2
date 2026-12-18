import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCover
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPair
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceData

/-! # The coefficient sequence in Proposition 13.7

## Implementation notes

Take the product of the two rings before forming sequences so that
the same row operator acts on both entries. A termwise calculation
of the difference alone would not determine the connecting map of
the resulting short exact sequence of complexes.
-/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- Pairs of sections on the two principal opens. -/
abbrev Local := (away 2) × (away 3)

/-- Both restrictions of the original integer. -/
def diagonal : ℤ →+ Local := (Int.castRingHom Local).toAddMonoidHom

/-- Fix the sign of the difference, right minus left. -/
def gap : Local →+ away 6 where
  toFun x := fromThree x.2 - fromTwo x.1
  map_zero' := by simp
  map_add' x y := by simp [add_sub_add_comm]

/-- A pair in the kernel is the restriction of an ordinary integer. -/
theorem exact_pair : Function.Exact diagonal gap := by
  intro x
  change fromThree x.2 - fromTwo x.1 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    have e : x.2.val = x.1.val := congrArg Subtype.val h
    obtain ⟨m,hm⟩ := integral _ x.1.property (e ▸ x.2.property)
    exact ⟨m,Prod.ext (Subtype.ext hm) (Subtype.ext (hm.trans e.symm))⟩
  · rintro ⟨m,rfl⟩
    exact Subtype.ext rfl

/-- The integer is uniquely determined. -/
theorem diagonal_mono : Function.Injective diagonal :=
  fun _ _ h => Int.cast_injective (α := ℚ) (congrArg (fun x : Local => x.1.val) h)

/-- A difference lift exists for every section on the overlap. -/
theorem gap_onto : Function.Surjective gap := by
  intro x
  obtain ⟨u,v,h⟩ := Binary.split x
  exact ⟨(u,v),h⟩

end SHIGURE.Coefficient
