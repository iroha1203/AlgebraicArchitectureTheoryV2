import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionLift
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample

/-! # Dependence on the specified identifications in Theorem 10.6

The test takes place after restricting to the common overlap of
Example 10.5. Even there the underlying object does not determine
the unique comparison without the two identifications.
-/

noncomputable section
namespace SHIGURE.Reconstruction.Example
open AlgebraicGeometry CategoryTheory Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- Keep the two labels and prescribe an identification. -/
def marked (e : two S ≅ two S) : Lift (𝟭 (ZariskiSheaf S)) (two S) := ⟨two S, e⟩

/-- With the identity target marking, the lifted identity is exactly the source marking. -/
theorem recover (e : two S ≅ two S) :
    (marked S e).descend (marked S (Iso.refl _)) (𝟙 _) = e.hom := by
  have h := (marked S e).comm (marked S (Iso.refl _)) (𝟙 _)
  change (marked S e).descend (marked S (Iso.refl _)) (𝟙 _) ≫ 𝟙 _ = e.hom ≫ 𝟙 _ at h
  exact (cancel_mono (𝟙 (two S))).mp h

/-- The same underlying identity may respect or fail to respect the markings. -/
theorem contrast (x : S) :
    (marked S (Iso.refl _)).descend (marked S (Iso.refl _)) (𝟙 _) = 𝟙 (two S) ∧
    (marked S (swap S)).descend (marked S (Iso.refl _)) (𝟙 _) ≠ 𝟙 (two S) := by
  rw [recover, recover]
  exact ⟨rfl, swap_ne _ x⟩

end SHIGURE.Reconstruction.Example
