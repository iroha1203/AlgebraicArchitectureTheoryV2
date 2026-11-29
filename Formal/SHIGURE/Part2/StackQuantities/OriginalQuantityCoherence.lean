import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCoherence

/-! # Coherence of restriction of the original quantities

The original per-type quantity maps restrict by the actual syntax-induced
pullback comparisons. Their identity and composition laws follow from those
of the original primitive module and set carriers.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)

/-- Identity restriction preserves the actual per-type quantity maps. -/
theorem restrictOriginalQuantities_id (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    restrictOriginalQuantities P valid (𝟙 T) q = q := by
  funext j
  exact B.quantityTypeRestrict_id valid.1 valid.2.1 valid.2.2.2.2.1
    valid.2.2.2.1 T hD (P.quantities.type j) (q j)

/-- Original quantities restrict coherently through two actual structure
arrows, including arbitrary maps of the underlying test schemes. -/
theorem restrictOriginalQuantities_comp {T₀ T₁ T₂ : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T₂ j).IsLocallySplit}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (q : OriginalQuantitiesWithValues P T₂ hD (unitModule T₂.base)) :
    restrictOriginalQuantities P valid (f ≫ g) q =
      restrictOriginalQuantities P valid f (restrictOriginalQuantities P valid g q) := by
  let h₁ : ∀ j, (B.setCarrier T₁ j).IsLocallySplit :=
    fun j => carrier_locallySplit_along valid.1 g j (hD j)
  let h₀ : ∀ j, (B.setCarrier T₀ j).IsLocallySplit :=
    fun j => carrier_locallySplit_along valid.1 f j (h₁ j)
  funext j
  exact B.quantityTypeRestrict_comp valid.1 valid.2.1 valid.2.2.2.2.1
    valid.2.2.2.1 f g h₀ h₁ hD (P.quantities.type j) (q j)

end SHIGURE.StackQuantities
