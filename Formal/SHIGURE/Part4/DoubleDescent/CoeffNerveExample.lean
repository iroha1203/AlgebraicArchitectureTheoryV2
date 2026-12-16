import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Diagonal normalization on the labels of Example 10.5

Take a constant diagram at the category of sheaves on the given
overlap. The base cover is the identity of that scheme. Both tests
use the actual pullbacks of schemes, with constant restriction functors.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve.Example
open AlgebraicGeometry CategoryTheory Opposite Copying MixedSquare.Example

variable (S : Scheme.{0})

/-- Constant coefficient category for the test on the common restriction. -/
def labels := ((CategoryTheory.Functor.const Scheme.{0}ᵒᵖ).obj
  (Cat.of (ZariskiSheaf S))).toPseudoFunctor'

/-- The one-member identity cover. -/
def cover (_ : Unit) : S ⟶ S := 𝟙 _

/-- The supplied identification is used also on the diagonal. -/
def sample (e : two S ≅ two S) : Raw (labels S) (cover S) :=
  ⟨fun _ => two S, Pi.isoMk fun _ => e⟩

/-- Normalization passes for identity and fails for label exchange. -/
theorem contrast (x : S) :
    valid (labels S) (cover S) (sample S (Iso.refl _)) ∧
      ¬ valid (labels S) (cover S) (sample S (swap S)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    change 𝟙 (two S) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  · intro i j k
    change (𝟙 (two S) ≫ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · intro h
    have e := h.1 ()
    change 𝟙 _ ≫ (swap S).hom ≫ 𝟙 _ = 𝟙 _ at e
    rw [Category.id_comp, Category.comp_id] at e
    exact swap_ne _ x e

end SHIGURE.CoeffPairs.Nerve.Example
