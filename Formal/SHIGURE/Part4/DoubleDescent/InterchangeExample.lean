import Formal.SHIGURE.Part4.DoubleDescent.InterchangeGrid
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample
import Mathlib.CategoryTheory.Products.Basic

/-! # Reading the two-point obstruction of Example 10.5 in a grid

On the common restriction retain the two open labels as a product.
The two vertical projections select these labels. Both declaration
projections read the same shared sort.
-/

noncomputable section
namespace SHIGURE.Transition.Grid.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- The two projections from the family of common restrictions. -/
def labels : Grid (ZariskiSheaf S × ZariskiSheaf S) (ZariskiSheaf S × ZariskiSheaf S)
    (ZariskiSheaf S) (ZariskiSheaf S) :=
  ⟨𝟭 _, 𝟭 _, CategoryTheory.Prod.fst _ _, CategoryTheory.Prod.snd _ _, 𝟭 _, 𝟭 _, CategoryTheory.Prod.fst _ _, CategoryTheory.Prod.snd _ _,
    ⟨Iso.refl _, Iso.refl _⟩, ⟨Iso.refl _, Iso.refl _⟩⟩

/-- Only the second horizontal transition can be nonidentity. -/
theorem compare (e : two S ≅ two S) :
    (labels S).Mixed (X := (two S, two S)) ((Iso.refl _).prod e) (Iso.refl _) ↔
      (edges S e).Mixed := by
  rw [MixedSquare.Example.mixed_iff]
  change 𝟙 _ ≫ 𝟙 _ ≫ e.hom ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ↔ _
  simp [eq_comm]

/-- The grid detects both the consistent and the obstructed case. -/
theorem contrast (x : S) :
    (labels S).Mixed (X := (two S, two S)) ((Iso.refl _).prod (Iso.refl (two S))) (Iso.refl _) ∧
    ¬ (labels S).Mixed (X := (two S, two S)) ((Iso.refl _).prod (swap S)) (Iso.refl _) := by
  rw [compare, compare, MixedSquare.Example.mixed_iff, MixedSquare.Example.mixed_iff]
  exact ⟨rfl, (swap_ne _ x).symm⟩

end SHIGURE.Transition.Grid.Example
