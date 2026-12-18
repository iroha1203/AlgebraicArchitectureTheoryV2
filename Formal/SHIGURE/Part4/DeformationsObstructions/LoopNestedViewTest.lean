import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNestedTest

/-! # Arrow descent that changes the local values in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test.Nested
open SHIGURE.Banded.Test (integers)

local instance : Groupoid data.G := integers

/-- Restrict a global displacement from the zeroth member. -/
def view : View data where
  read := fun {x y} A f => data.cut (top A)
    (i := everywhere _ x) (j := everywhere _ y) f
  id x A := data.cut_id (top A) (everywhere _ x)
  comp := fun {x y z} A f g => data.cut_comp (top A) (i := everywhere _ x)
    (j := everywhere _ y) (k := everywhere _ z) f g
  cut := fun {x y A _} h f => data.cut_cut h (top A)
    (i := everywhere _ x) (j := everywhere _ y) f

/-- The value on the large patch determines all the other values. -/
theorem descent : view.Descent := by
  intro x y b h
  refine ⟨b 0,fun i => ?_,fun f hf => ?_⟩
  · exact (h (piece cover i) 0 i (top _) le_rfl).trans (data.cut_self (b i))
  · exact (data.cut_self (i := everywhere (piece cover 0) x)
      (j := everywhere _ y) f).symm.trans (hf 0)

/-- A nonzero global displacement really becomes zero locally. -/
theorem changes :
    view.read (x := ()) (y := ()) (piece cover 0) (1 : ℤ) ≠
      view.read (x := ()) (y := ()) (piece cover 1) (1 : ℤ) := by
  classical
  have hn : ¬ piece cover 0 ≤ piece cover 1 := by
    intro h
    have e : false ∈ cover 1 := h (show false ∈ cover 0 by simp [cover])
    simp [cover] at e
  change (if piece cover 0 ≤ piece cover 0 then (1 : ℤ) else 0) ≠
    (if piece cover 0 ≤ piece cover 1 then (1 : ℤ) else 0)
  rw [if_pos le_rfl,if_neg hn]
  exact one_ne_zero

/-- The comparison equivalence works for every choice of reference arrows. -/
def comparison (g : Transitions data) : Global data ≌ Fixed g :=
  view.equivalence g (choices data) effective descent

end Test.Nested

end SHIGURE.Banded.Loop
