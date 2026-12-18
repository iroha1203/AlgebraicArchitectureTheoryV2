import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTripleExample

/-! # Effective and ineffective restriction of arrows in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test
local instance : Groupoid diagram.G := integers

/-- Restrict all global integer arrows unchanged. -/
def faithfulView : View diagram where
  read := fun {_ _} _ f => f
  id _ _ := rfl
  comp := fun {_ _ _} _ _ _ => rfl
  cut := fun {_ _ _ _} _ _ => rfl

/-- Matching on this cover says that all four integers coincide. -/
theorem descent : faithfulView.Descent := by
  intro x y b h
  refine ⟨b 0,fun i => ?_,fun f hf => hf 0⟩
  exact h (piece repeated 0) 0 i (inside _ 0) (inside _ i)

/-- The full comparison retains the automorphisms of the original object. -/
def exampleEquivalence : Global diagram ≌ Fixed (constant 1) :=
  faithfulView.equivalence _ (choices diagram) effective descent

/-- A functorial restriction erasing all integer displacements. -/
def blindView : View diagram where
  read := fun {_ _} _ _ => (0 : ℤ)
  id _ _ := rfl
  comp := fun {_ _ _} _ _ _ => (zero_add (0 : ℤ)).symm
  cut := fun {_ _ _ _} _ _ => rfl

/-- Object effectivity alone does not ensure descent of arrows. -/
theorem blind : ¬ blindView.Descent := by
  intro h
  have e := blindView.separated (x := ()) (y := ()) h (0 : ℤ) (1 : ℤ) (fun _ => rfl)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) e

/-- Even with unchanged restrictions, a nonconstant family fails
the necessary matching test. -/
theorem mismatch :
    ¬ View.Match (D := diagram) (x := ()) (y := ())
      (fun i => if i = 0 then (0 : ℤ) else (1 : ℤ)) := by
  intro h
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (h (piece repeated 0) 0 1 (inside _ 0) (inside _ 1))

end Test

end SHIGURE.Banded.Loop
