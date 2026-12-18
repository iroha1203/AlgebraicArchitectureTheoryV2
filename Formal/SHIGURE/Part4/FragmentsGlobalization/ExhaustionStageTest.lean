import Formal.SHIGURE.Part4.Ariadne.PieceExample
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRealize
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionSurjective

/-! # Adding the three-cell of the two-loop example in Construction 13.4

## Implementation notes

The first stage retains the face on which the two loop operations are
compared. Adding the three-cell at stage one makes the first inclusion
strict and tests coverage of both rewrite scripts. A constant sequence
of copies of the face would miss that cell.
-/

noncomputable section
namespace SHIGURE.Exhaustion.Test
open Ariadne Ariadne.CellExample Ariadne.ReferenceExample

/-- The closed pieces of Construction 11.2, with the whole presentation
at every positive index. -/
def loopCover : Cover cells where
  part
    | 0 => boundary
    | _ + 1 => Closed.whole cells
  inc := by
    intro i j h
    cases j with
    | zero =>
      have e : i = 0 := Nat.eq_zero_of_le_zero h
      subst i
      exact Closed.Sub.refl _
    | succ _ => exact Closed.sub_whole _
  vertices _ := ⟨0, trivial⟩
  edges _ := ⟨0, trivial⟩
  faces _ := ⟨0, trivial⟩
  triples _ := ⟨1, trivial⟩

/-- The round trip in Setting 11.1 first acquires its comparison with
the empty script at stage one. -/
theorem loopCover_strict :
    (loopCover.part 0).Sub (loopCover.part 1) ∧ ¬ (loopCover.part 1).Sub (loopCover.part 0) :=
  strict_sub

/-- With the first loop fixed as in Definition 11.4, any initial cochain
extends to a compatible family. Construction 13.4 recovers a unique
global cochain for that family in the actual relative complex. -/
theorem loopCover_extension {G : Type*} [CommGroup G] (g : G) (q : ℕ)
    (x : (stage loopCover firstLoop (frame g) 0).X q) :
    ∃ xs : ∀ n, (stage loopCover firstLoop (frame g) n).X q,
      xs 0 = x ∧ (∀ n, xs n = (next loopCover firstLoop (frame g) n).f q (xs (n+1))) ∧
      ∃! y : (firstLoop.relative (frame g)).X q,
        ∀ n, (atStage loopCover firstLoop (frame g) n).f q y = xs n := by
  obtain ⟨z, hz⟩ := onto loopCover firstLoop (frame g) 0 q x
  let xs (n : ℕ) : (stage loopCover firstLoop (frame g) n).X q :=
    Nat.casesOn (motive := fun i => (stage loopCover firstLoop (frame g) i).X q)
      n x (fun _ => z)
  have h : ∀ n, xs n = (next loopCover firstLoop (frame g) n).f q (xs (n+1)) := by
    intro n
    cases n with
    | zero => exact hz.symm
    | succ _ =>
      change z = (LocalKernel.restriction firstLoop (frame g)
        (Closed.Sub.refl (Closed.whole cells))).f q z
      rw [LocalKernel.restriction_id, HomologicalComplex.id_f, AddCommGrpCat.id_apply]
  exact ⟨xs, rfl, h, recovers loopCover firstLoop (frame g) q xs h⟩

end SHIGURE.Exhaustion.Test
