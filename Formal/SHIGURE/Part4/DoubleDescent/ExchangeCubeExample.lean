import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeMixed
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeExample

/-! # A third diagonal direction on the two open labels in Example 10.5 -/

noncomputable section
namespace SHIGURE.Transition.Grid.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- The third restriction is the unit on the common overlap. -/
def diagonalCube : Cube (labels S) (labels S) (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _) where
  top := ⟨Iso.refl _, Iso.refl _⟩
  side := ⟨Iso.refl _, Iso.refl _⟩
  bottom := ⟨Iso.refl _, Iso.refl _⟩
  back := ⟨Iso.refl _, Iso.refl _⟩
  left_src _ := rfl
  left_tgt _ := rfl
  right_src _ := rfl
  right_tgt _ := rfl

/-- One of the two horizontal labels can vary. -/
def horizontalEdge (e : two S ≅ two S) : Data (labels S).p (labels S).q :=
  ⟨(two S, two S), (Iso.refl _).prod e⟩

/-- The two vertical labels agree. -/
def verticalEdge : Data (labels S).r (labels S).s := ⟨(two S, two S), Iso.refl _⟩

/-- Testing the transported labels detects the same exchange at the second open. -/
theorem cube_contrast (x : S) :
    let test := fun e : two S ≅ two S =>
      (labels S).Mixed (X := (two S, two S))
        ((diagonalCube S).top.move (horizontalEdge S e)).iso
        ((diagonalCube S).side.move (verticalEdge S)).iso
    test (Iso.refl _) ∧ ¬ test (swap S) := by
  intro test
  have h (e : two S ≅ two S) : test e ↔ (edges S e).Mixed :=
    ((diagonalCube S).mixed_iff (X := (two S, two S))
      (horizontalEdge S e).iso (verticalEdge S).iso).symm.trans (compare S e)
  rw [h, h, MixedSquare.Example.mixed_iff, MixedSquare.Example.mixed_iff]
  exact ⟨rfl, (swap_ne _ x).symm⟩

end SHIGURE.Transition.Grid.Example
