import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordUnique
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingWords

/-! # Reading the primitive cyclic operations in Section 12.4

## Implementation notes

The integer reading in Section 12.4 is the canonical exponent of an
actual permutation. Taking an arbitrary integer representative separately
on each region could change it under restriction, even when the residue
is unchanged. Reading each component in the same range gives equality
of the integer readings before passage to the quotient.
-/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)

/-- Read the unique exponent in the range from zero to m minus one.
The empty family is read as the sole element of the zero ring. -/
def exponent {A : Set (V ⊕ E)} (s : atoms m A) : scalars ℤ A :=
  ⟨fun i => ((read (s.val i)).val : ℤ),fun i j =>
    congrArg (fun t : rotations m => ((read t).val : ℤ)) (s.property i j)⟩

/-- The three assignments of Theorem 12.6 are natural by component deletion. -/
def reading (m : ℕ) [NeZero m] (U : I → Set (V ⊕ E)) :
    Saga.Reading (presentation m U) (equations m U) where
  support _ _ := ()
  index _ _ := ()
  read _ s := exponent s
  support_map _ _ := rfl
  index_map _ _ := rfl
  read_map _ _ := rfl

/-- The actual residual of the exponent is the displacement of the letter. -/
theorem chi_apply (s : atoms m X.unop.val) (i : Point X.unop.val) :
    (residues m U X ((reading m U).chi X s)).val i = atZero (s.val i) :=
  (Int.cast_natCast _).trans (read_cast _)

end Graph
end SHIGURE.Rotation
