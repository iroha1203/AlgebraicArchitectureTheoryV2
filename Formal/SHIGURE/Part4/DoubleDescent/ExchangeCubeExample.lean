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

/-- Keep every common refinement constant and change just one exchange. -/
private def markedGrid (e : two S ≅ two S) :
    Grid (ZariskiSheaf S) (ZariskiSheaf S) (ZariskiSheaf S) (ZariskiSheaf S) :=
  let k := (Functor.const (ZariskiSheaf S)).obj (two S)
  ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, k, k, k, k,
    ⟨(Functor.const (ZariskiSheaf S)).mapIso e, Iso.refl _⟩,
    ⟨Iso.refl _, Iso.refl _⟩⟩

/-- With the third exchanges fixed to identities, the swap at just
one vertex violates the two orders of exchange. -/
theorem no_marked_cube (x : S) :
    ¬ ∃ W : Cube (markedGrid S (Iso.refl _)) (markedGrid S (swap S))
          (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _),
      W.bottom.src.hom.app (two S) = 𝟙 (two S) ∧
      W.back.src.hom.app (two S) = 𝟙 (two S) := by
  rintro ⟨W, h, k⟩
  have eq := W.left_src (two S)
  change 𝟙 (two S) ≫ W.bottom.src.hom.app (two S) ≫ 𝟙 (two S) =
    (swap S).hom ≫ 𝟙 (two S) ≫ W.back.src.hom.app (two S) at eq
  rw [h, k] at eq
  exact swap_ne S x (by simpa using eq.symm)

end SHIGURE.Transition.Grid.Example
